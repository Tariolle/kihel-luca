module

public import KihelFareyAggregate_1449_1569
public import KihelFareyAggregate_1569_1689
public import KihelFareyAggregate_1689_1809
public import KihelFareyAggregate_1809_1929
public import KihelFareyAggregate_1929_2049
public import KihelFareyAggregate_2049_2169
public import KihelFareyAggregate_2169_2289
public import KihelFareyAggregate_2289_2409
public import KihelFareyAggregate_2409_2529
public import KihelFareyAggregate_2529_2649
public import KihelFareyAggregate_2649_2769
public import KihelFareyAggregate_2769_2889

public section
namespace KihelFarey
theorem band_1449_2889 {n Q y : Nat} (lo : 1449 ≤ n) (hi : n < 2889) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1569 : n<1569
  · exact band_1449_1569 (by omega) stop1569 hQ hd
  by_cases stop1689 : n<1689
  · exact band_1569_1689 (by omega) stop1689 hQ hd
  by_cases stop1809 : n<1809
  · exact band_1689_1809 (by omega) stop1809 hQ hd
  by_cases stop1929 : n<1929
  · exact band_1809_1929 (by omega) stop1929 hQ hd
  by_cases stop2049 : n<2049
  · exact band_1929_2049 (by omega) stop2049 hQ hd
  by_cases stop2169 : n<2169
  · exact band_2049_2169 (by omega) stop2169 hQ hd
  by_cases stop2289 : n<2289
  · exact band_2169_2289 (by omega) stop2289 hQ hd
  by_cases stop2409 : n<2409
  · exact band_2289_2409 (by omega) stop2409 hQ hd
  by_cases stop2529 : n<2529
  · exact band_2409_2529 (by omega) stop2529 hQ hd
  by_cases stop2649 : n<2649
  · exact band_2529_2649 (by omega) stop2649 hQ hd
  by_cases stop2769 : n<2769
  · exact band_2649_2769 (by omega) stop2769 hQ hd
  exact band_2769_2889 (by omega) hi hQ hd
end KihelFarey
