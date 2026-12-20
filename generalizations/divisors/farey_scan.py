#!/usr/bin/env python3
"""Find exact determinant-one intervals for all square parts of products of divisors.
Generated numerals are untrusted; their inequalities can be checked in Lean's kernel.
"""
from dataclasses import dataclass
from math import gcd,isqrt,prod
from pathlib import Path
import argparse,sys,time
sys.set_int_max_str_digits(100000)

@dataclass(frozen=True)
class Cert:
    base: int
    a: int
    b: int
    c: int
    d: int

def neighbors(A,B,S):
    p0,q0,p1,q1=0,1,1,0
    while B:
        k=A//B
        q2=q0+k*q1
        if q2>S: break
        p0,q0,p1,q1=p1,q1,p0+k*p1,q2
        A,B=B,A-k*B
    if B==0:
        # The proxy already has an admissible denominator: choose it as the left endpoint.
        assert 0<q1<=S
        d=S if q1==1 else (-pow(p1,-1,q1))%q1
        d+=(S-d)//q1*q1
        assert 0<d<=S
        return p1,q1,(1+p1*d)//q1,d
    k=(S-q0)//q1
    p0,q0=p0+k*p1,q0+k*q1
    if p0*q1>p1*q0:
        p0,q0,p1,q1=p1,q1,p0,q0
    return p0,q0,p1,q1

def bracket(D,S):
    assert D>0 and S>0
    k=2*S.bit_length()+40
    B=1<<k
    A=isqrt(D<<(2*k))
    z,x=divmod(A,B)
    a,b,c,d=neighbors(x,B,S)
    ok=(b>0 and d>0 and b+d>S and c*b==a*d+1
         and (z*b+a)**2 <= D*b*b and (D+1)*d*d < (z*d+c)**2)
    return Cert(z,a,b,c,d) if ok else None

def factor(n):
    a=[];p=2
    while p*p<=n:
        e=0
        while n%p==0:e+=1;n//=p
        if e:a.append((p,e))
        p+=1
    if n>1:a.append((n,1))
    return a

def data(n,N):
    fs=factor(n);tau=prod(e+1 for _,e in fs)
    exps=[(p,tau*e//2) for p,e in fs]
    T=prod(p**e for p,e in exps)
    Q,F=divmod(N,T);assert F==0
    F=Q
    S=isqrt(T)
    cores=[1]
    for p,_ in reversed(fs):cores+=list(p*k for k in cores)
    out=[(r,bracket(F*r,S)) for r in cores]
    return F,T,S,exps,out

def row_source(n,F,T,S,exps,out,mode):
    assert all(c is not None for r,c in out)
    big = hex if mode in ('hex','root') else str
    rows=[]
    for r,c in out:
        if mode=='root':
            shift=max(0,c.base.bit_length()-32)
            seed=(c.base>>shift)+1
            base=f'rootFrom (F{n}*{r}) ({seed} <<< {shift}) 16'
        else:
            base=big(c.base)
        rows.append(f'({r},⟨{base}, {c.a}, {c.b}, {c.c}, {c.d}⟩)')
    ws=', '.join(rows)
    k=(n//100)*100
    return f"""private def F{n} : Nat := {big(F)}
private def T{n} : Nat := {T}
private def S{n} : Nat := {S}
private def exps{n} : List (Nat × Nat) := {exps}
private def certs{n} : List (Nat × Gap) := [{ws}]
private theorem check{n} : (certs{n}.all fun (r,w) => w.check (F{n}*r) S{n}) = true := by decide +kernel
private theorem sBound{n} : T{n} < (S{n}+1)^2 := by decide +kernel
private theorem matches{n} : (certs{n}.map Prod.fst) = cores (exps{n}.map Prod.fst) := by decide +kernel
private theorem T_eq_{n} : divProd {n} = T{n} := by decide +kernel
private theorem fact_{n}_checked : F{n}*T{n} = factorial {n} := by
  change F{n}*T{n} = factFrom 1 0 ({k}+{n-k})
  rw [factFrom_add, anchor_{k}]
  decide +kernel
theorem exclude_{n} {{Q y : Nat}} (hQ : 0 < Q) (hd : Q ∣ divProd {n}) : factorial {n}/Q+1 ≠ y^2 := by
  rw [T_eq_{n}] at hd
  exact exclude exps{n} certs{n} fact_{n}_checked (by decide +kernel) (by decide +kernel)
    sBound{n} matches{n} check{n} hQ hd
#print axioms exclude_{n}
"""

HEADER='module\n\npublic import KihelFareyAnchors\n\npublic section\nnamespace KihelFarey\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n'

def emit(root,n,F,T,S,exps,out,mode):
    path=root/f'FareyRaw{n}.lean'
    path.write_text(HEADER+row_source(n,F,T,S,exps,out,mode)+'end KihelFarey\n')

def main():
    p=argparse.ArgumentParser();p.add_argument('indices',nargs='*',type=int)
    p.add_argument('--lo',type=int,default=101);p.add_argument('--hi',type=int,default=7999)
    p.add_argument('--emit',type=Path);p.add_argument('--mode',choices=('decimal','hex','root'),default='decimal');p.add_argument('--every',type=int,default=500)
    a=p.parse_args();indices=set(a.indices or range(a.lo,a.hi+1));fac=1
    if a.emit:a.emit.mkdir(parents=True,exist_ok=True)
    start=time.monotonic();passed=miss=count=0;pairs=rectangles=0
    for n in range(1,max(indices)+1):
        fac*=n
        if n not in indices:continue
        F,T,S,e,certs=data(n,fac);count+=len(certs)
        fails=[r for r,g in certs if g is None]
        if fails:
            miss+=1;print('MISS',n,fails,flush=True)
        else:
            passed+=1
            u=prod(k+1 for p,k in e); v=prod(k//32+1 if p in (2,3) else k+1 for p,k in e)
            pairs+=u;rectangles+=v
            if a.emit:emit(a.emit,n,F,T,S,e,certs,a.mode)
            if a.indices or (passed+miss)%a.every==0:
                print('pass',n,len(certs),u,v,f'{time.monotonic()-start:.3f}s cumulative',flush=True)
    print('total',passed,miss,'cores',count,'pairs',pairs,'rectangles',rectangles,f'{time.monotonic()-start:.3f}s')

if __name__=='__main__':main()
