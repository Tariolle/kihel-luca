#!/usr/bin/env python3
"""Materialize the reduced odd and early radical-three Gauss certificates.
Run generate_odd_lean.py first in the same directory: it supplies the exact
overall factorial cache, prime certificates and separate late r=3 chain.
"""
import argparse, ast, math, pathlib, re, struct

ap=argparse.ArgumentParser()
ap.add_argument('bin',type=pathlib.Path)
ap.add_argument('out',type=pathlib.Path)
ap.add_argument('--kept-shard',type=int,default=1024)
ap.add_argument('--kept-chunk',type=int,default=8)
ap.add_argument('--early-shard',type=int,default=8192)
a=ap.parse_args()
assert a.kept_shard%a.kept_chunk==0 and a.early_shard%512==0
limit=350000
src='GaussOddGenerated'
dest=a.out/src
code=(a.out/(src+'.lean')).read_text()
qs=ast.literal_eval(re.search(r'^def qs : List ℕ := (\[.*\])$',code,re.M)[1])
M=math.prod(qs)
raw=a.bin.read_bytes()
assert struct.unpack_from('<4I',raw)==(0x47413133,1000000,6000000,32)
assert list(struct.unpack_from('<32I',raw,16))[:len(qs)]==qs
j=144
ns=[]
three=[]
count=0
for n in range(1,1000000):
    k=raw[j]; j+=1
    fp=[int.from_bytes(raw[j+3*i:j+3*i+3],'little') for i in range(k)]
    j+=3*k
    support=sorted(set(fp)-{2})
    K=(1<<len(support))-1
    if n%3==0:
        assert support[0]==3
        word=int.from_bytes(raw[j:j+4],'little')
        assert word>0
        three.append(word)
    if n<limit:
        chosen=[]
        for i in range(1,K+1):
            S=[p for f,p in enumerate(support) if (i>>f)&1]
            if S==[3]: continue
            if (n%2==0 or len(S)>1) and not all((p%8 in (1,7)) for p in S): continue
            if not (n<80000 or (S==[5] and n<150000) or (len(S)>1 and n<350000)): continue
            word=int.from_bytes(raw[j+4*(i-1):j+4*i],'little')
            assert word or (n,S)==(5,[5])
            chosen.append(word)
        f=sum(p<<(20*i) for i,p in enumerate(fp))
        w=sum(z<<(32*i) for i,z in enumerate(chosen))
        ns.append((f,w))
        count+=len(chosen)
    j+=4*K
assert len(raw)-j==4*(2000000-333334)
assert len(three)==333333 and len(ns)==limit-1

def join(names,op):
    if len(names)==1:return names[0]
    h=len(names)//2
    return f'({op} {join(names[:h],op)} {join(names[h:],op)})'
def emit(name,imports,body):
    head='module\n'+'\n'.join('public import '+m for m in imports)+f'''\n
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace {src}
'''
    (dest/(name+'.lean')).write_text(head+body+f'\nend {src}\n')
names=[]
existing={f.name:f for f in dest.glob('K[0-9]*.lean')}
for i in range(1,limit,a.kept_shard):
    e=min(i+a.kept_shard,limit)
    nm=f'K{i:06}'
    names.append(nm)
    existing.pop(nm+'.lean',None)
    body=['open KihelGauss.OddSieve\n']
    leaves=[]
    for j in range(i,e,a.kept_chunk):
        k=min(j+a.kept_chunk,e)
        rows='[\n'+',\n'.join('  ('+hex(f)+','+hex(w)+')' for f,w in ns[j-1:k-1])+'\n]'
        f=f'R{j}'
        leaves.append(f)
        body.append(f'private theorem {f} : Kept primes factorialAt {j} {k} :=\n'
                    f'  Kept.chunk {j} {rows} (by decide +kernel)\n')
    body.append(f'theorem {nm} : Kept primes factorialAt {i} {e} := {join(leaves,"Kept.join")}\n')
    emit(nm,[src+'.Snapshot','GaussOddKept'],''.join(body))
for f in existing.values():f.unlink()
emit('KeptAll',[src+'.'+nm for nm in names],f'''
open KihelGauss.OddSieve
theorem keptOdd : Kept primes factorialAt 1 {limit} := {join(names,"Kept.join")}
#print axioms keptOdd
''')

x=2
starts=['open KihelGauss.ThreeSieve\n']
parts=[]
for i in range(1,333334,a.early_shard):
    e=min(i+a.early_shard,333334)
    xi=x
    nm=f'E{i:06}'
    parts.append(nm)
    body=starts.copy()
    leaves=[]
    for j in range(i,e,512):
        k=min(j+512,e)
        xj=x
        for t in range(j,k):x=x*((3*t+1)*(3*t+2))%M
        w=sum(z<<(32*l) for l,z in enumerate(three[j-1:k-1]))
        f=f'R{j}'
        leaves.append(f)
        body.append(f'private theorem {f} : Verified primes {j} {k} {xj} {x} :=\n'
                    f'  Verified.chunk primes_valid (w:={hex(w)}) (k:={k-j}) (by decide +kernel)\n')
    body.append(f'theorem {nm} : Verified primes {i} {e} {xi} {x} := {join(leaves,"Verified.join")}\n')
    emit(nm,[src],''.join(body))
assert x==int(re.search(r'^theorem startThree : (\d+)=',(dest/'StartThree.lean').read_text(),re.M)[1])
emit('EarlyAll',[src+'.'+nm for nm in parts],f'''
open KihelGauss.ThreeSieve
theorem earlyThree : Verified primes 1 333334 2 {x} := {join(parts,"Verified.join")}
theorem startEarly : 2=prod3 1%primes.modulus := by decide +kernel
#print axioms earlyThree
#print axioms startEarly
''')
print(f'kept {count} odd words over 1≤n<{limit} ({len(names)} shards); early r=3 {len(three)} words ({len(parts)} shards)')
