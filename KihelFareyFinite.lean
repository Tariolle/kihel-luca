module

public import KihelFareyAggregate_9_8000
public import KihelFareySmall

public section
namespace KihelFarey

theorem finite_classification {n Q y : Nat} (hn : 0<n) (hb : n<8000) (hQ : 0<Q) (hd : Q ∣ divProd n) :
    factorial n/Q+1=y^2 ↔ Solutions n Q y := by
  refine ⟨?_,candidates_sound⟩
  intro h
  by_cases hsmall : n≤8
  · exact finite_small hn hsmall hQ hd h
  · exact False.elim (band_9_8000 (by omega) hb hQ hd h)

#print axioms finite_classification

end KihelFarey
