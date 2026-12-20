#!/usr/bin/env python3
"""Materialize resumable Lean sources for both odd-radical certificate intervals."""
import argparse, pathlib,struct,math
p=argparse.ArgumentParser()
p.add_argument('bin',type=pathlib.Path)
p.add_argument('out',type=pathlib.Path)
p.add_argument('--pilot',action='store_true')
p.add_argument('--skip-main',action='store_true',help='main coverage is supplied by generate_kept_lean.py instead')
p.add_argument('--stride',type=int,default=4)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
data=a.bin.read_bytes()
magic,N,E,Q=struct.unpack_from('<4I',data)
assert magic==0x47413133 and (N,E,Q)==(1000000,6000000,32)
qs=list(struct.unpack_from('<32I',data,16))
assert all(q>E and q%4==3 for q in qs)
off=144
ns=[]
mx=0
for n in range(1,N):
    k=data[off];off+=1
    pf=[int.from_bytes(data[off+3*i:off+3*(i+1)],'little') for i in range(k)]
    off+=3*k
    support=sorted(set(pf)-{2})
    nwords=(1<<len(support))-1
    ws=data[off:off+4*nwords]
    off+=4*nwords
    if nwords: mx=max(mx,max(((int.from_bytes(ws[j:j+4],'little')-1)%32
                              for j in range(0,len(ws),4) if ws[j:j+4]!=b'\0'*4),default=0))
    fw=sum(p<<(20*i) for i,p in enumerate(pf))
    ns.append((fw,int.from_bytes(ws,'little')))
start3=(N+2)//3
stop3=(E+2)//3
w3=data[off:]
assert len(w3)==4*(stop3-start3)
mx=max(mx,max((b-1)%32 for b in w3[::4]))
qs=qs[:mx+1]
mod=math.prod(qs)
name='GaussOddGenerated'
dest=a.out/name
dest.mkdir(exist_ok=True)
stride=a.stride
assert stride>0 and N%stride==0

def factor(m):
    l=[];d=2
    while d*d<=m:
        while m%d==0: l.append(d);m//=d
        d=3 if d==2 else d+2
    if m>1: l.append(m)
    return l

done=set()
proofs=[]
def prime_proof(q):
    if q in done:return
    done.add(q)
    if q<50:
        proofs.append(f'private theorem p{q} : Nat.Prime {q} := by decide +kernel\n')
        return
    l=factor(q-1)
    for d in l:prime_proof(d)
    m=next(z for z in range(2,q) if pow(z,q-1,q)==1 and
        all(pow(z,(q-1)//d,q)!=1 for d in set(l)))
    rs='|'.join('rfl' for _ in l)
    ds=' | '.join('exact p'+str(d) for d in sorted(set(l)))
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
for q in qs:prime_proof(q)
prime_text=''.join(proofs)
prime_cases='\n'.join(f'  · exact p{qs[i] if i<len(qs) else qs[0]}' for i in range(32))
def header(imports):
    return 'module\n'+'\n'.join('public import '+m for m in imports)+f'''\n
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace {name}
'''
def emit(file,imports,body):
    (dest/(file+'.lean')).write_text(header(imports)+body+f'\nend {name}\n')
(a.out/(name+'.lean')).write_text(header(['GaussOddSieve','GaussThreeSieve','GaussPrimeWitness','Mathlib.Tactic.IntervalCases'])+f'''
open KihelGauss.DoubleSieve
{prime_text}
def qs : List ℕ := {qs}
def primes : PrimeSet := ⟨{mod}, fun i ↦ qs[i]?.getD {qs[0]},32⟩
def stride : ℕ := {stride}
private def test (i : ℕ) : Bool := decide (primes.pick i%4=3 ∧ 2<primes.pick i ∧ primes.pick i∣primes.modulus)
private theorem test_all : (List.range primes.count).all test=true := by decide +kernel
theorem primes_valid : primes.Valid := by
  constructor
  intro i hi
  refine ⟨?_,of_decide_eq_true (List.all_eq_true.mp test_all i (List.mem_range.mpr hi))⟩
  change i<32 at hi
  interval_cases i
{prime_cases}
end {name}
''')
def join(names,op):
    if len(names)==1:return names[0]
    h=len(names)//2
    return f'({op} {join(names[:h],op)} {join(names[h:],op)})'
def dispatch(names,lo=0,var='i'):
    if len(names)==1:return names[0]
    h=len(names)//2
    return f'(if {var}<{lo+h} then {dispatch(names[:h],lo,var)} else {dispatch(names[h:],lo+h,var)})'
# Published factorial recurrence, with data packed into small numerical words.
x=1
snap=[x]
for i in range(1,N+1):
    x=x*i%mod
    if i%stride==0:snap.append(x)
width=((mod.bit_length()+7)//8)*8
group=32
packed=[hex(sum(v<<(k*width) for k,v in enumerate(snap[j:j+group])))
        for j in range(0,len(snap),group)]
datapart=[]
for i in range(0,len(packed),64):
    nm='S'+str(i//64).zfill(3)
    datapart.append(nm)
    expr=dispatch(packed[i:i+64])
    emit(nm,[name],f'def {nm} (i : ℕ) : ℕ := {expr}\n')
expr=dispatch([nm+' (g%64)' for nm in datapart],var='g/64')
emit('Snapshot',[f'{name}.{j}' for j in datapart],f'''
def snapshot (i : ℕ) : ℕ :=
  let g := i/{group}
  (({expr}) >>> ({width}*(i%{group}))) % (2^{width})
def factorialAt : ℕ→ℕ := Kihel.Certificate.Fac.readAt primes.modulus stride snapshot
''')
limit=N//stride
facts=[]
for i in range(0,limit,2048):
    e=min(i+2048,limit)
    if a.pilot and i!=0 and e!=limit:continue
    nm='F'+str(i).zfill(6)
    facts.append(nm)
    expr=join([f'(Fac.Good.block {j} {min(128,e-j)} (by decide +kernel))' for j in range(i,e,128)],'Fac.Good.join')
    emit(nm,[name+'.Snapshot'],f'''
open Kihel.Certificate
theorem {nm} : Fac.Good primes.modulus stride snapshot {i} {e} := {expr}
''')
if not a.pilot:
    expr=join(facts,'Fac.Good.join')
    emit('FactorAll',[f'{name}.{j}' for j in facts],f'''
open Kihel.Certificate
theorem factAll : Fac.Good primes.modulus stride snapshot 0 {limit} := {expr}
theorem fac_correct (i : ℕ) (hi : i≤{N}) :
    factorialAt i%primes.modulus = i.factorial%primes.modulus := by
  rw [factorialAt,Fac.Good.readAt_spec factAll (by decide +kernel) i (by unfold stride; omega)]
  simp
#print axioms fac_correct
''')

# Main coverage. Each source contains multiple individually resumable/checked chunks.
covered=[]
for i in (() if a.skip_main else range(1,N,2048)):
    e=min(i+2048,N)
    if a.pilot and i!=1 and e!=N:continue
    nm='B'+str(i).zfill(6)
    covered.append(nm)
    src=['open KihelGauss.OddSieve\n']
    expr=[]
    for j in range(i,e,128):
        k=min(j+128,e)
        rows='[\n'+',\n'.join('  ('+hex(f)+','+hex(w)+')' for f,w in ns[j-1:k-1])+'\n]'
        fn='R'+str(j)
        expr.append(fn)
        src.append(f'private theorem {fn} : Covered primes factorialAt {j} {k} :=\n'
          f'  Covered.chunk {j} {rows} (by decide +kernel)\n')
    src.append(f'theorem {nm} : Covered primes factorialAt {i} {e} := {join(expr,"Covered.join")}\n')
    emit(nm,[name+'.Snapshot'],''.join(src))
if not a.pilot and not a.skip_main:
    emit('RowsAll',[f'{name}.{j}' for j in covered],f'''
open KihelGauss.OddSieve
theorem mainOdd : Covered primes factorialAt 1 {N} := {join(covered,"Covered.join")}
#print axioms mainOdd
''')

# Extra r=3 state starts at the same product as n=0, then witnesses at n>=1e6.
stride3=4096
x=1; starts=[]
bound=(start3//stride3)*stride3
initial3=[1]
for i in range(start3):
    x=x*((3*i+1)*(3*i+2))%mod
    if (i+1)%stride3==0:initial3.append(x)
x0=x
emit('StartThree',[name],f'''
open KihelGauss.ThreeSieve
def readThreeStart (i : ℕ) : ℕ := {dispatch([str(v) for v in initial3])}
theorem goodThreeStart : Good primes.modulus readThreeStart {stride3} 0 {bound//stride3} :=
  {join([f'(Good.chunk {i} 1 (by decide +kernel))' for i in range(bound//stride3)],'Good.join')}
theorem startThree : {x0}=prod3 {start3}%primes.modulus := by
  rw [← Good.readAt_spec goodThreeStart (by decide +kernel) (by decide)]
  decide +kernel
''')
three=[]
for i in range(start3,stop3,8192):
    e=min(stop3,i+8192)
    src=['open KihelGauss.ThreeSieve\n']
    xi=x
    names=[]
    for j in range(i,e,512):
        k=min(j+512,e)
        xj=x
        for t in range(j,k):x=x*((3*t+1)*(3*t+2))%mod
        if not a.pilot or i==start3 or e==stop3:
            fn='R'+str(j)
            word=int.from_bytes(w3[4*(j-start3):4*(k-start3)],'little')
            src.append(f'private theorem {fn} : Verified primes {j} {k} {xj} {x} :=\n'
              f'  Verified.chunk primes_valid (w:={hex(word)}) (k:={k-j}) (by decide +kernel)\n')
            names.append(fn)
    if not names:continue
    nm='T'+str(i).zfill(7)
    three.append(nm)
    src.append(f'theorem {nm} : Verified primes {i} {e} {xi} {x} := {join(names,"Verified.join")}\n')
    emit(nm,[name],''.join(src))
if not a.pilot:
    emit('ThreeAll',[f'{name}.{j}' for j in three]+[name+'.StartThree'],f'''
open KihelGauss.ThreeSieve
theorem bandThree : Verified primes {start3} {stop3} {x0} {x} := {join(three,"Verified.join")}
#print axioms bandThree
''')
print(f'generated {len(datapart)} data parts, {len(facts)} factorial parts, {len(covered)} main parts, {len(three)} Three parts')
