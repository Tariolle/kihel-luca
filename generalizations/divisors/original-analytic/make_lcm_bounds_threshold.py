"""Generate kernel-checked b_i values at every comparison index and verify inequalities.
Requires anchors at every multiple of 100 up to 40,000; all hypotheses are discharged
except the (separate) semantic identification of extend with Mathlib lcmUpto.
"""
from pathlib import Path
from math import lcm
import sys
m=int(sys.argv[1]) if len(sys.argv)>1 else 800
d=[264,72,72,58,40,31,26,19,16]
start=int(sys.argv[2]) if len(sys.argv)>2 else 0
A=list(range(8000+40*start,8000+40*(start+m),40))
I=sorted({i for a in A for i in [a+40]+[a//j for j in range(2,11)]})
def sel(i):return f'(extend 1 0 {i}).log2'
dest=Path(sys.argv[3] if len(sys.argv)>3 else "KihelGeneratedLcmBounds.lean")
with dest.open('w') as f:
    f.write('import KihelGeneratedLcm\nnamespace KihelDivisors\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n')
    l=1;k=0;b={}
    for i in I:
        for j in range(k+1,i+1): l=lcm(l,j)
        k=i;s=i//100*100;b[i]=l.bit_length()-1
        f.write(f'private theorem b_{i} : {sel(i)} = {b[i]} := by\n')
        f.write(f'  change (extend 1 0 ({s}+{i-s})).log2 = {b[i]}\n')
        f.write(f'  rw [extend_add, anchor_{s}]\n  apply (Nat.log2_eq_iff (by decide +kernel)).mpr\n  decide +kernel\n')
    for a in A:
        right=' + '.join(f'{c}*{sel(a//j)}' for j,c in enumerate(d,2))
        f.write(f'theorem comparison_{a} : 736*6932*({sel(a+40)}+1) < 5400000*{a} + 6931*({right}) := by\n')
        f.write('  simp only ['+', '.join(sorted({f"b_{i}" for i in [a+40]+[a//j for j in range(2,11)]}))+']\n  decide +kernel\n')
    f.write(f'#print axioms comparison_{A[-1]}\nend KihelDivisors\n')
print(f'{len(I)} b_i values; {len(A)} comparisons')
