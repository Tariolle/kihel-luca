module

public import KihelFareyAggregate_4329_4449
public import KihelFareyAggregate_4449_4569
public import KihelFareyAggregate_4569_4689
public import KihelFareyAggregate_4689_4809
public import KihelFareyAggregate_4809_4929
public import KihelFareyAggregate_4929_5049
public import KihelFareyAggregate_5049_5169
public import KihelFareyAggregate_5169_5289
public import KihelFareyAggregate_5289_5409
public import KihelFareyAggregate_5409_5529
public import KihelFareyAggregate_5529_5649
public import KihelFareyAggregate_5649_5769

public section
namespace KihelFarey
theorem band_4329_5769 {n Q y : Nat} (lo : 4329 ≤ n) (hi : n < 5769) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4449 : n<4449
  · exact band_4329_4449 (by omega) stop4449 hQ hd
  by_cases stop4569 : n<4569
  · exact band_4449_4569 (by omega) stop4569 hQ hd
  by_cases stop4689 : n<4689
  · exact band_4569_4689 (by omega) stop4689 hQ hd
  by_cases stop4809 : n<4809
  · exact band_4689_4809 (by omega) stop4809 hQ hd
  by_cases stop4929 : n<4929
  · exact band_4809_4929 (by omega) stop4929 hQ hd
  by_cases stop5049 : n<5049
  · exact band_4929_5049 (by omega) stop5049 hQ hd
  by_cases stop5169 : n<5169
  · exact band_5049_5169 (by omega) stop5169 hQ hd
  by_cases stop5289 : n<5289
  · exact band_5169_5289 (by omega) stop5289 hQ hd
  by_cases stop5409 : n<5409
  · exact band_5289_5409 (by omega) stop5409 hQ hd
  by_cases stop5529 : n<5529
  · exact band_5409_5529 (by omega) stop5529 hQ hd
  by_cases stop5649 : n<5649
  · exact band_5529_5649 (by omega) stop5649 hQ hd
  exact band_5649_5769 (by omega) hi hQ hd
end KihelFarey
