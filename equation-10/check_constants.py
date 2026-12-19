"""Vérification en rationnels, sans float, des constantes de preuve.md."""
from fractions import Fraction as F
from math import isqrt

def check(condition, description):
    """Conserver les vérifications même sous python -O."""
    if not condition:
        raise SystemExit(f"Échec de la vérification — {description}")

def sqrt_lower(x, scale=10**12):
    x = F(x)
    return F(isqrt(x.numerator*scale**2//x.denominator), scale)

def log_bounds(x, K=20):
    """Réduire x=2^j * y avec 1<=y<2, puis série en (y-1)/(y+1)."""
    x=F(x)
    if x < 1:
        a,b=log_bounds(1/x,K)
        return -b,-a
    j=0
    while x >= 2:
        x /= 2
        j += 1
    def inside(t):
        t = (F(t)-1)/(t+1)
        s = 2*sum(t**(2*k+1)/(2*k+1) for k in range(K))
        return s, s+2*t**(2*K+1)/(1-t*t)
    a,b=inside(2); c,d=inside(x)
    return j*a+c, j*b+d

q=F(13,4)
r=(F('3.02446579'),F('1.74617613'))
check(r[0]**4 < q**4 * F(3,4), "minorant de r₀")
check(r[1]**4 < q**4 / 12, "minorant de r₁")
E=list(map(lambda n:F(n,1000),[0,736,472,400,328,270,230,199,173,154,138]))
eta=F('.23567')
rate=[(sqrt_lower(t)-1)/(q-1) for t in r]
check(sum(rate)/2 > eta, "pente moyenne")
for m in range(1,11):
    if m == 1: gg=F(-1,2)
    elif m == 2: gg=F(0)
    else:
        d=F(m,2)-1
        cs=[min(F(m,2),(1+t)*d/2) for t in r]
        check(all(0<=d<=c<=F(m,2) for c in cs), f"paramètres c et d pour m={m}")
        gg=sum((sqrt_lower(t*d*(2*c-d))-c)/(q-1) for t,c in zip(r,cs))
    check(gg>=eta*m-E[m], f"gain moyen pour m={m}")
check(F(3,2)+4*eta<3 and 5*eta<3, "correction au premier 3")
j=(2,4,5,7,8,10,11,13,14)
check(all(t-t//3==k for k,t in enumerate(j,2)), "seuils de multiplicité")
U=E[1]*F('1.01624')-F('.98')*sum((E[k-1]-E[k])/t for k,t in enumerate(j,2))
check(U < F('.566') and F(10**6,14)>7481, "majorant de W_E")
check(F(6,7)*F(16,17)*F(22,23)*F(30,31)>F(2,3), "minorant de γ₄")
g5=F(6,7)*F(16,17)*F(22,23)*F(30,31)*F(40,41)
check(g5==F(2534400,3478727) and g5>F('.72'), "valeur de γ₅")
check(log_bounds(2)[0] > F('.69') and 2534400>2**21, "minorant de log Q₅")
check(log_bounds(F(2*10**6,3))[0] > F('13.4'), "minorant de log(2·10⁶/3)")
check(F('.72')*13>F(2,3)*F('12.4'), "comparaison des deux minorants")
check(F('.069')*F(2,3)*F('12.4') == F('.5704'), "coefficient de n")
log2=log_bounds(2)[1]
log3=log_bounds(3)[1]
check(log2<F('.70') and log3<F('1.10') and F('.069')*2*log2<F('.1'), "majorants de log 2 et log 3")
check(log_bounds(q)[1] < F('1.18') and log_bounds(q-1)[0] > F('.81'), "bornes de log q et log(q−1)")
budg_hi=2*F('1.18')+2*(q/(q-1)*F('1.18')-F('.81'))-F('4.83')
check(10+log3/2+max(0,log3+budg_hi)+3*log3+log2/6<20, "somme des corrections")
check(eta-F(1,6)>F('.069'), "pente après correction")
check((F('.5704')-F('.566'))*10**6>20+F('.1'), "contradiction pour n ≥ 10⁶")
print("Vérifié en rationnels: 10 poids, pente, corrections et borne n < 1000000.")
print("Coefficient rationnel du majorant de W_E:", U)

