module

public import KihelFareyAggregate_7209_7329
public import KihelFareyAggregate_7329_7449
public import KihelFareyAggregate_7449_7569
public import KihelFareyAggregate_7569_7689
public import KihelFareyAggregate_7689_7809
public import KihelFareyAggregate_7809_7929
public import KihelFareyAggregate_7929_8000

public section
namespace KihelFarey
theorem band_7209_8000 {n Q y : Nat} (lo : 7209 ≤ n) (hi : n < 8000) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7329 : n<7329
  · exact band_7209_7329 (by omega) stop7329 hQ hd
  by_cases stop7449 : n<7449
  · exact band_7329_7449 (by omega) stop7449 hQ hd
  by_cases stop7569 : n<7569
  · exact band_7449_7569 (by omega) stop7569 hQ hd
  by_cases stop7689 : n<7689
  · exact band_7569_7689 (by omega) stop7689 hQ hd
  by_cases stop7809 : n<7809
  · exact band_7689_7809 (by omega) stop7809 hQ hd
  by_cases stop7929 : n<7929
  · exact band_7809_7929 (by omega) stop7929 hQ hd
  exact band_7929_8000 (by omega) hi hQ hd
end KihelFarey
