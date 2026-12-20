#!/usr/bin/env python3
"""Find exact integer floor-profile certificates for Gauss odd radicals."""
from math import log
import argparse, json, pathlib
import numpy as np
from scipy.optimize import linprog
p=argparse.ArgumentParser()
p.add_argument('b',type=int)
p.add_argument('--periods',nargs='+',type=int,default=[420,840,2520,5040,27720,360360])
a=p.parse_args()
scale=10**6
out=[]
for M in a.periods:
    D=np.array([i for i in range(2,M+1) if M%i==0],dtype=np.int64)
    J=np.arange(1,M,dtype=np.int64)
    err=np.array([0,736,472,400,328,270,230,199,173,154,138],dtype=np.int64)
    T=err[np.minimum(J-J//a.b,10)]*(scale//1000)
    def B(vals):return -np.mod(J[vals,None],D)/D
    F=T/scale
    inds=np.unique(np.r_[np.arange(min(len(J),2000)),np.linspace(0,len(J)-1,1500,dtype=int)])
    for i in range(50):
        sol=linprog(-np.log(D)/D,A_ub=-B(inds),b_ub=-F[inds], bounds=[(-5,5)]*len(D),method='highs')
        assert sol.success
        vals=np.concatenate([B(np.arange(t,min(len(J),t+12000)))@sol.x for t in range(0,len(J),12000)])
        res=F-vals
        if np.max(res)<1e-8: break
        inds=np.unique(np.r_[inds,np.argpartition(res,-min(len(J),3000))[-3000:]])
    else: raise RuntimeError(f'unfinished oscillatory LP for period {M}')
    w={d:int(round(c*scale)) for d,c in zip(map(int,D[:-1]),sol.x[:-1])}
    w[1]=int(round(-sum(sol.x/D)*scale))
    def balance():w[M]=-sum(c*(M//d) for d,c in w.items() if d!=M)
    def val():
        x=np.zeros_like(J)
        for d,c in w.items():x+=c*(J//d)
        return x
    balance();w[1]+=int(np.max(np.maximum(0,(T-val()+J-1)//J)));balance()
    assert np.all(val()>=T)
    assert sum(c*(M//d) for d,c in w.items())==0
    slope=-sum(c*log(d)/d for d,c in w.items())/scale
    err1=sum(abs(c) for c in w.values())/scale
    out.append(dict(b=a.b,M=M,scale=scale,slope=slope,abs_sum=err1,weights=sorted((d,c) for d,c in w.items() if c)))
    print('factor',a.b,'P',M,'slope',slope,'error',err1,'at100k',slope+.138*5.4/M+err1*(1+log(100000))/100000, flush=True)
pathlib.Path(f'profile-odd-{a.b}.json').write_text(json.dumps(out,indent=2)+'\n')
