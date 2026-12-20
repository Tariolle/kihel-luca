#!/usr/bin/env python3
"""Regenerate a candidate balanced factorial profile (requires NumPy/SciPy).

The optimizer is not trusted. All inequalities are checked again with integer
arithmetic below and are intended to be checked by the Lean verifier.
"""
import json
from pathlib import Path
from math import log
import numpy as np
from scipy.optimize import linprog

M, scale = 360360, 10**6
D = np.array([i for i in range(2, M+1) if M%i == 0], dtype=np.int64)
J = np.arange(1, M, dtype=np.int64)
err = np.array([736,472,400,328,270,230,199,173,154,138], dtype=np.int64)
T = err[np.minimum((J-1)//2,9)] * (scale//1000)
F = T / scale
def B(vals):
    return -np.mod(J[vals,None],D) / D
inds=np.unique(np.r_[np.arange(2000),np.linspace(0,len(J)-1,1500,dtype=int)])
for i in range(40):
    sol=linprog(-np.log(D)/D,A_ub=-B(inds),b_ub=-F[inds],bounds=[(-20,20)]*len(D),method="highs")
    assert sol.success
    vals=np.concatenate([B(np.arange(a,min(len(J),a+12000))) @ sol.x for a in range(0,len(J),12000)])
    res=F-vals
    if np.max(res)<1e-8:
        break
    inds=np.unique(np.r_[inds,np.argpartition(res,-min(len(J),3000))[-3000:]])
else:
    raise RuntimeError("no periodic candidate")
weights = {d: int(round(c*scale)) for d,c in zip(map(int,D[:-1]),sol.x[:-1])}
weights[1] = int(round((-sum(sol.x/D))*scale))
def balance():
    weights[M] = -sum(c*(M//d) for d,c in weights.items() if d!=M)
balance()
def values():
    a = np.zeros_like(J)
    for d,c in weights.items():
        a += c*(J//d)
    return a
mm = int(np.max(np.maximum(0,(T-values()+J-1)//J)))
weights[1] += mm
balance()
V=values()
assert np.all(V>=T)
assert sum(c*(M//d) for d,c in weights.items()) == 0
weights=sorted((d,c) for d,c in weights.items() if c!=0)
abs_sum = sum(abs(c) for d,c in weights)
primes = [2,3,5,7,11,13]
def val(p,d):
    e=0
    while d%p==0:
        d//=p
        e+=1
    return e
coef = [sum(-c*(M//d)*val(p,d) for d,c in weights) for p in primes]
a_float=sum(c*log(p) for c,p in zip(coef,primes))/(scale*M)
out = dict(M=M,scale=scale,weights=weights,abs_sum=abs_sum,coef=coef,
           target=err.tolist(),min_exact_slack=int(np.min(V-T)),fix_first=mm)
Path(__file__).with_name("profile.json").write_text(json.dumps(out,indent=2)+"\n")
print("period, count, sum abs",M,len(weights),abs_sum)
print("exact balance, minimal exact slack, repair",0,out["min_exact_slack"],mm)
print("exact log numerator coefficients",coef)
print("floating slope for orientation only",a_float)
