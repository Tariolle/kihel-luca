#!/usr/bin/env python3
"""Materialize the Lean period-2520 certificate, reusing GaussProfile's proof."""
from pathlib import Path
import json,re
d=next(x for x in json.load(open('profile-odd-5.json')) if x['M']==2520)
w=d['weights']
def rr(l): return ',\n    '.join(', '.join(f'({a},{b})' for a,b in l[i:i+7]) for i in range(0,len(l),7))
s=Path('GaussProfile.lean').read_text()
s=s.replace('Direct weighted prime mass bound for odd double factorials; the optimizer is not trusted.','Tighter weighted prime mass bound when small forbidden multiples are of b≥5.').replace('KihelGauss.Profile','KihelGauss.OddProfile')
s=s.replace('360360','2520').replace('250000000','80000').replace('(j+1)/2','j-j/5').replace('((N/p+1)/2)','(N/p-(N/p)/5)')
s=re.sub(r'private def negW[^\n]*\n(?:.*\n)*?private def L',lambda _:f'private def negW : List (ℕ×ℕ) := [{rr([(a,-b) for a,b in w if b<0])}]\nprivate def posW : List (ℕ×ℕ) := [{rr([(a,b) for a,b in w if b>0])}]\nprivate def L',s,count=1)
assert '3100346' not in s
l='[0,736000,472000,400000,328000,328000,270000,230000,199000,173000,173000,154000]'
s=re.sub(r'\[0,736000,736000,[\d,\s]+154000,154000\]',l,s)
s=s.replace('j<19','j<12')
def v(p,q):
    e=0
    while q%p==0:q//=p;e+=1
    return e
cs={p:sum(c*(360360//u)*v(p,u) for u,c in w) for p in (2,3,5,7,11,13)}
start=s.index('private lemma coeff :')
end=s.index('private lemma balanced',start)
props=' ∧\n    '.join(f'coef {p} L= {v}' for p,v in cs.items())
ex=' +\n      '.join(f'{-v}*log {p}' for p,v in cs.items() if v)
s=s[:start]+f'''private lemma coeff :
    {props} := by
  decide +kernel

private lemma slope :
    -((L.map fun t ↦ (t.2:ℝ)*log t.1/t.1).sum) ≤ 580507 := by
  have hh := sum_log_eq L spec.1 smooth_all
  obtain ⟨c2,c3,c5,c7,c11,c13⟩ := coeff
  rw [c2,c3,c5,c7,c11,c13] at hh
  push_cast at hh
  have ht : (0:ℝ) + {ex} ≤ 580507*360360 := by beal_num
  linarith

'''+s[end:]
s=s.replace('526000000','38786500').replace('631880','580507').replace('≤ 21*(N:ℝ)/80000','≤ 13*(N:ℝ)/80000').replace('log (80000:ℝ)<20','log (80000:ℝ)<12').replace('(0.632:ℝ)','(0.588:ℝ)')
s=s.replace('sum_log_eq L spec.1 smooth_all','sum_log_eq L specWide smooth_all')
s=s.replace('private lemma smooth_all', '''private lemma specWide : ∀ t∈L, 0<t.1 ∧ t.1∣360360 :=
  fun t ht ↦ ⟨(spec.1 t ht).1,(spec.1 t ht).2.trans (by decide : 2520∣360360)⟩

private lemma balancedWide :
    ((L.map fun t ↦ t.2*((360360/t.1:ℕ):ℤ)).sum)=0 := by decide +kernel

private lemma smooth_all''')
s=s.replace('sum_inv_eq L spec.1','sum_inv_eq L specWide').replace('rw [spec.2,Int.cast_zero]','rw [balancedWide,Int.cast_zero]')
assert s.count(l)==2,s.count(l)
Path('GaussOddProfile.lean').write_text(s)
print(cs)
