module

public import KihelFareyCases_7449_7459
public import KihelFareyCases_7459_7469
public import KihelFareyCases_7469_7479
public import KihelFareyCases_7479_7489
public import KihelFareyCases_7489_7499
public import KihelFareyCases_7499_7509
public import KihelFareyCases_7509_7519
public import KihelFareyCases_7519_7529
public import KihelFareyCases_7529_7539
public import KihelFareyCases_7539_7549
public import KihelFareyCases_7549_7559
public import KihelFareyCases_7559_7569

public section
namespace KihelFarey
theorem band_7449_7569 {n Q y : Nat} (lo : 7449 ≤ n) (hi : n < 7569) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7459 : n<7459
  · exact band_7449_7459 (by omega) stop7459 hQ hd
  by_cases stop7469 : n<7469
  · exact band_7459_7469 (by omega) stop7469 hQ hd
  by_cases stop7479 : n<7479
  · exact band_7469_7479 (by omega) stop7479 hQ hd
  by_cases stop7489 : n<7489
  · exact band_7479_7489 (by omega) stop7489 hQ hd
  by_cases stop7499 : n<7499
  · exact band_7489_7499 (by omega) stop7499 hQ hd
  by_cases stop7509 : n<7509
  · exact band_7499_7509 (by omega) stop7509 hQ hd
  by_cases stop7519 : n<7519
  · exact band_7509_7519 (by omega) stop7519 hQ hd
  by_cases stop7529 : n<7529
  · exact band_7519_7529 (by omega) stop7529 hQ hd
  by_cases stop7539 : n<7539
  · exact band_7529_7539 (by omega) stop7539 hQ hd
  by_cases stop7549 : n<7549
  · exact band_7539_7549 (by omega) stop7549 hQ hd
  by_cases stop7559 : n<7559
  · exact band_7549_7559 (by omega) stop7559 hQ hd
  exact band_7559_7569 (by omega) hi hQ hd
end KihelFarey
