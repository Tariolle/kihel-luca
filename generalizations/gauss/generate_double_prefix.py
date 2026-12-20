#!/usr/bin/env python3
"""Join a contiguous prefix of the already verified standard double shards."""
import argparse,pathlib,re
p=argparse.ArgumentParser()
p.add_argument('source',type=pathlib.Path)
p.add_argument('count',type=int)
a=p.parse_args()
name='GaussDoubleGenerated'
d=a.source/name
fs=sorted(d.glob('B[0-9]*.lean'))[:a.count]
assert len(fs)==a.count and fs
xs=[]
for f in fs:
    m=re.search(r'^theorem '+f.stem+r' : Verified primes (\d+) (\d+) (\d+) (\d+) :=$',f.read_text(),re.M)
    xs.append((f.stem,*m.groups()))
assert xs[0][1]=='0' and all(x[2]==y[1] and x[4]==y[3] for x,y in zip(xs,xs[1:]))
def join(t):
    if len(t)==1:return t[0]
    h=len(t)//2
    return f'(Verified.join {join(t[:h])} {join(t[h:])})'
_,i,_,x,_=xs[0]
_,_,k,_,y=xs[-1]
nm=f'Prefix{a.count:03}'
(d/(nm+'.lean')).write_text('module\n'+'\n'.join(f'public import {name}.{x[0]}' for x in xs)+f'''\n
@[expose] public section
namespace {name}
open KihelGauss.DoubleSieve
theorem prefix{a.count:03} : Verified primes {i} {k} {x} {y} :=
  {join([ar[0] for ar in xs])}
#print axioms prefix{a.count:03}
end {name}
''')
print(f'{nm}: {i}≤m<{k}')
