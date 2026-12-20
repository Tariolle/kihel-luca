#!/usr/bin/env python3
import sys
from pathlib import Path
sys.set_int_max_str_digits(100000)
N=int(sys.argv[1]) if len(sys.argv)>1 else 8000
step=100
with Path('KihelFareyAnchors.lean').open('w') as f:
    f.write('module\n\npublic import KihelFareyExact\n\n@[expose] public section\nnamespace KihelFarey\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\ndef factorial_0 : Nat := 1\ntheorem anchor_0 : factFrom 1 0 0 = factorial_0 := rfl\n')
    z=1
    for n in range(1,N+1):
        z*=n
        if n%step==0:
            f.write(f'''def factorial_{n} : Nat := {z}
theorem anchor_step_{n} : factFrom factorial_{n-step} {n-step} {step} = factorial_{n} := by decide +kernel
theorem anchor_{n} : factFrom 1 0 {n} = factorial_{n} := by
  change factFrom 1 0 ({n-step}+{step}) = factorial_{n}
  rw [factFrom_add, anchor_{n-step}]
  exact anchor_step_{n}
''')
    f.write(f'#print axioms anchor_{N//step*step}\nend KihelFarey\n')
