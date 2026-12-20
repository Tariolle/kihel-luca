"""Generate bounded kernel computations and link every seed to extend 1 0."""
from math import lcm
import sys
from pathlib import Path
sys.set_int_max_str_digits(100000)
N = int(sys.argv[1]) if len(sys.argv)>1 else 8000
stride = int(sys.argv[2]) if len(sys.argv)>2 else 100
with Path('KihelGeneratedLcm.lean').open('w') as f:
    f.write('import KihelLcmRecurrence\nnamespace KihelDivisors\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\ndef L_0 : Nat := 1\ntheorem anchor_0 : extend 1 0 0 = L_0 := rfl\n')
    s, value = 0,1
    for i in range(1,N+1):
        value = lcm(value,i)
        if i % stride == 0 or i == N:
            f.write(f'def L_{i} : Nat := {value}\ntheorem step_{i} : extend L_{s} {s} {i-s} = L_{i} := by decide +kernel\n')
            f.write(f'theorem anchor_{i} : extend 1 0 {i} = L_{i} := by\n')
            f.write(f'  change extend 1 0 ({s}+{i-s}) = L_{i}\n')
            f.write(f'  rw [extend_add, anchor_{s}]\n  exact step_{i}\n')
            s = i
    f.write(f'#print axioms anchor_{N}\nend KihelDivisors\n')
