from math import isqrt, prod
from array import array
from hashlib import sha256
from sys import byteorder

N=10**6
PS=(1000003,1000039,1000099,1000151,1000159,1000171,1000183,
    1000187,1000199,1000211,1000231,1000291,1000303,1000367,
    1000403,1000423,1000427,1000507,1000547,1000579,1000619,1000639)

def generate():
    tau=[0]*N
    for d in range(1,N):
        for i in range(d,N,d):
            tau[i]+=1
    w=array('I',[0])*(N-1)
    left=list(range(1,N))
    for j,p in enumerate(PS):
        sq=bytearray(p)
        for t in range(p//2+1): sq[t*t%p]=1
        f=1
        nxt=[]
        k=0
        for n in range(1,left[-1]+1):
            f=f*n%p
            if n!=left[k]: continue
            k+=1
            d=pow(n,tau[n]//2,p)
            if tau[n]%2:d=d*isqrt(n)%p
            r=d*(d+f)%p
            if sq[r]:
                nxt.append(n)
            else:
                a=pow(-r,(p+1)//4,p)
                assert 0<a<p and (a*a+r)%p==0
                w[n-1]=(a<<5)|j
        left=nxt
    assert left==[4,5]
    return w

def spf_table():
    spf=array('I',range(N))
    for p in range(2,isqrt(N-1)+1):
        if spf[p]==p:
            for n in range(p*p,N,p):
                if spf[n]==n:spf[n]=p
    return spf

def actual_divisors(n, spf):
    ds=[1]
    while n>1:
        p=spf[n]
        old=ds[:]
        q=1
        while n%p==0:
            n//=p
            q*=p
            ds.extend(d*q for d in old)
    return ds

def verify(ws):
    if len(ws)!=N-1:raise ValueError('bad coverage')
    for p in PS:
        if p%4!=3 or not all(p%d for d in range(2,isqrt(p)+1)):
            raise ValueError('bad prime')
    spf=spf_table()
    M=prod(PS)
    f=1
    for n,w in enumerate(ws,1):
        f=f*n%M
        if n==4 or n==5:
            if w!=0:raise ValueError('bad survivor')
            continue
        j,a=w&31,w>>5
        if j>=len(PS):raise ValueError(f'bad prime index for {n}')
        p=PS[j]
        d=prod(actual_divisors(n,spf))%p
        if not (0<a<p and (a*a+d*(d+f))%p==0):
            raise ValueError(f'bad witness for {n}')
    for n,y in ((4,2),(5,5)):
        if prod(d for d in range(1,n+1) if n%d)+1 != y*y:
            raise ValueError(f'bad claimed solution for {n}')
    return N-3

if __name__=='__main__':
    data=generate()
    count=verify(data)
    if data.itemsize!=4:raise RuntimeError('array itemsize')
    if byteorder!='little':data.byteswap()
    print('exclusions:',count)
    print('solutions: (4,2), (5,5)')
    print('sha256:',sha256(data.tobytes()).hexdigest())
    if byteorder!='little':data.byteswap()
    data[8]=0
    try:
        verify(data)
    except ValueError as ex:
        print('negative control:',ex)
    else:
        raise AssertionError('mutant accepted')
