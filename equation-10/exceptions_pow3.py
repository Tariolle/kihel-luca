from math import isqrt, prod
def isprime(q):
    return q >= 2 and all(q % j for j in range(2,isqrt(q)+1))
def gauss(n,q):
    b=1
    for j in range(1,n,3):
        b=b*j % q
        if j+1<n: b=b*(j+1) % q
    return b
def quotient(n,q):
    # Independent factorial quotient evaluation, all terms < q so denominator invertible.
    fac,small=1,1
    for j in range(2,n+1):
        fac=fac*j % q
        if j==n//3: small=fac
    return fac*pow(pow(3,n//3,q)*small%q,-1,q)%q
for exponent in [13,14]:
    n=3**exponent
    q=n+((3-n)%4 or 4)
    while True:
        if isprime(q):
            r=gauss(n,q)
            a=pow((-1-r)%q,(q+1)//4,q)
            if a and (r+1+a*a)%q==0:
                assert q>n and q%4==3 and 0<a<q
                assert quotient(n,q)==r
                print(exponent,n,q,r,a,flush=True)
                break
        q+=4

