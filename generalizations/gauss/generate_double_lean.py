#!/usr/bin/env python3
"""Materialize resumable Lean sources from odd_double.cpp's binary certificate."""
import argparse, pathlib, struct, math
p=argparse.ArgumentParser()
p.add_argument('certificate',type=pathlib.Path)
p.add_argument('out',type=pathlib.Path)
p.add_argument('--start',type=int,default=0,help='first original block index')
p.add_argument('--blocks',type=int,default=None,help='how many blocks to generate')
p.add_argument('--shard-blocks',type=int,default=64)
p.add_argument('--jump',action='store_true')
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
data=a.certificate.read_bytes()
magic,N,Q,L=struct.unpack_from('<4I',data)
assert magic==0x47443233 and Q==32 and L==4096
qs=list(struct.unpack_from('<32I',data,16))
assert all(q> N and q%4==3 for q in qs)
K=((N+1)//2)
r=1;delta=4096;period=2048
sq={(y*y)%delta for y in range(delta)}
flags=[]
for m in range(period):
    flags.append((r+1)%delta in sq)
    r=r*(2*m+1)%delta
assert r==1
wbits=sum(1<<j for j in range(period) if flags[j])
off=16+4*Q
blocks=[]
mx=0
for start in range(0,K,L):
    assert struct.unpack_from('<I',data,off)[0]==start
    rs=struct.unpack_from('<32I',data,off+4)
    off+=4+4*Q
    end=min(K,start+L)
    m=sum(flags[i%period] and i not in (2,3) for i in range(start,end))
    b=data[off:off+5*m]
    assert len(b)==5*m
    mx=max(mx,max((b[i]%32 for i in range(0,len(b),5)),default=0))
    off+=5*m
    blocks.append((start,end,rs,b))
assert struct.unpack_from('<I',data,off)[0]==K
rs=struct.unpack_from('<32I',data,off+4)
assert off+4+4*Q==len(data)
blocks.append((K,K,rs,b''))
sqs=qs[:mx+1]
mod=math.prod(sqs)
bs=[(mod//q)*pow(mod//q,-1,q) for q in sqs]
def crt(rs):return sum(r*b for r,b in zip(rs,bs))%mod
def hexn(n):return hex(n)
assert crt(blocks[0][2])==1
radix=2**40
name='GaussDoubleGenerated'
def factor(m):
    l=[];d=2
    while d*d<=m:
        while m%d==0: l.append(d);m//=d
        d=3 if d==2 else d+2
    if m>1:l.append(m)
    return l

ps=set()
proofs=[]
def prime_proof(q):
    if q in ps:return
    ps.add(q)
    if q<50:
        proofs.append(f'private theorem p{q} : Nat.Prime {q} := by decide +kernel\n')
        return
    l=factor(q-1)
    for d in l:prime_proof(d)
    m=next(z for z in range(2,q) if pow(z,q-1,q)==1 and
        all(pow(z,(q-1)//d,q)!=1 for d in set(l)))
    ds=' | '.join('exact p'+str(d) for d in sorted(set(l)))
    rs='|'.join('rfl' for _ in l)
    proofs.append(f'''private theorem p{q} : Nat.Prime {q} := by
  refine KihelGauss.PrimeWitness.prove {q} {m} {l} (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with {rs}
    all_goals first | {ds}
  · intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with {rs} <;> decide +kernel
''')
for q in sqs:prime_proof(q)
prime_text=''.join(proofs)
prime_cases='\n'.join(f'  · exact p{sqs[i] if i<len(sqs) else sqs[0]}' for i in range(32))

head=f'''module
public import GaussDoubleSieve
import GaussPrimeWitness
import Mathlib.Tactic.IntervalCases
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace {name}
open KihelGauss.DoubleSieve
{prime_text}
def qs : List ℕ := {sqs}
def primes : PrimeSet := ⟨{mod}, fun i ↦ qs[i]?.getD {sqs[0]}, 32⟩
def bits : ℕ := {hexn(wbits)}
def radix : ℕ := {radix}
theorem bits_ok : bitCheck bits period 0 1=true := by decide +kernel
private def test (i : ℕ) : Bool := decide (primes.pick i%4=3 ∧ 2<primes.pick i ∧ primes.pick i ∣ primes.modulus)
private theorem test_all : (List.range primes.count).all test=true := by decide +kernel
theorem primes_valid : primes.Valid := by
  constructor
  intro i hi
  refine ⟨?_,of_decide_eq_true (List.all_eq_true.mp test_all i (List.mem_range.mpr hi))⟩
  change i<32 at hi
  interval_cases i
{prime_cases}
end {name}
'''
if a.jump:
    head=head.replace('public import GaussDoubleSieve','public import GaussFastJump')
    pofs=[i for i in range(period) if flags[i]]
    head=head.replace('def radix :',f'def offsets : List ℕ := {pofs}\ntheorem offsets_ok : offsetCheck bits offsets=true := by decide +kernel\ndef radix :')
(a.out/(name+'.lean')).write_text(head)
src=a.out/name
src.mkdir(exist_ok=True)
a1=min(len(blocks)-1,a.start)
a2=min(len(blocks)-1,a1+a.blocks) if a.blocks is not None else len(blocks)-1
parts=[]
def leaf(bl,idx):
    s,e,rs,d=bl
    return (s,e,crt(rs),crt(blocks[idx+1][2]),int.from_bytes(d,'little'))
def term(names):
    if len(names)==1: return names[0]
    h=len(names)//2
    return '('+('Verified.join ' if a.jump else 'Checked.joinWith ')+term(names[:h])+' '+term(names[h:])+')'
ctx='Verified primes' if a.jump else 'Checked primes bits radix'
for g in range(a1,a2,a.shard_blocks):
    stop=min(a2,g+a.shard_blocks)
    blockname='B'+str(g).zfill(5)
    z=[f'module\npublic import {name}\n@[expose] public section\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\nnamespace {name}\nopen KihelGauss.DoubleSieve\n']
    names=[]
    for i in range(g,stop):
        s,e,x,y,w=leaf(blocks[i],i)
        nm='row'+str(i)
        names.append(nm)
        if a.jump:
            z.append(f'private theorem {nm} : {ctx} {s} {e} {x} {y} :=\n'
              f'  Verified.sparseChunk (w:={hexn(w)}) (len:={e-s}) (radix:=radix) primes_valid bits_ok offsets_ok (by decide +kernel) (by decide +kernel)\n')
        else:
            z.append(f'private theorem {nm} : {ctx} {s} {e} {x} {y} :=\n'
              f'  Checked.fastChunk (words:={hexn(w)}) (len:={e-s}) (by decide +kernel)\n')
    s,_,x,_,_=leaf(blocks[g],g)
    _,e,_,y,_=leaf(blocks[stop-1],stop-1)
    z.append(f'theorem {blockname} : {ctx} {s} {e} {x} {y} :=\n  {term(names)}\n')
    z.append(f'end {name}\n')
    (src/(blockname+'.lean')).write_text(''.join(z))
    parts.append((blockname,s,e,x,y))
if parts:
    _,s,_,x,_=parts[0];_,_,e,_,y=parts[-1]
    z='module\n'+'\n'.join('public import '+name+'.'+t[0] for t in parts)
    z+=f'''\n@[expose] public section
namespace {name}
open KihelGauss.DoubleSieve
theorem allBlocks : {ctx} {s} {e} {x} {y} :=\n  {term([t[0] for t in parts])}
#print axioms allBlocks
end {name}
'''
    (src/'All.lean').write_text(z)
print(f'generated {a2-a1} blocks, {len(parts)} shards, using {mx+1} primes (unused indices default to first prime)')
