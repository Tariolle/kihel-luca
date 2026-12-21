module

public import KihelFareyAggregate_9_1449
public import KihelFareyAggregate_1449_2889
public import KihelFareyAggregate_2889_4329
public import KihelFareyAggregate_4329_5769
public import KihelFareyAggregate_5769_7209
public import KihelFareyAggregate_7209_8000

public section
namespace KihelFarey
theorem band_9_8000 {n Q y : Nat} (lo : 9 ≤ n) (hi : n < 8000) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1449 : n<1449
  · exact band_9_1449 (by omega) stop1449 hQ hd
  by_cases stop2889 : n<2889
  · exact band_1449_2889 (by omega) stop2889 hQ hd
  by_cases stop4329 : n<4329
  · exact band_2889_4329 (by omega) stop4329 hQ hd
  by_cases stop5769 : n<5769
  · exact band_4329_5769 (by omega) stop5769 hQ hd
  by_cases stop7209 : n<7209
  · exact band_5769_7209 (by omega) stop7209 hQ hd
  exact band_7209_8000 (by omega) hi hQ hd
end KihelFarey
