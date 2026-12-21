module

public import KihelFareyCases_3489_3499
public import KihelFareyCases_3499_3509
public import KihelFareyCases_3509_3519
public import KihelFareyCases_3519_3529
public import KihelFareyCases_3529_3539
public import KihelFareyCases_3539_3549
public import KihelFareyCases_3549_3559
public import KihelFareyCases_3559_3569
public import KihelFareyCases_3569_3579
public import KihelFareyCases_3579_3589
public import KihelFareyCases_3589_3599
public import KihelFareyCases_3599_3609

public section
namespace KihelFarey
theorem band_3489_3609 {n Q y : Nat} (lo : 3489 ≤ n) (hi : n < 3609) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3499 : n<3499
  · exact band_3489_3499 (by omega) stop3499 hQ hd
  by_cases stop3509 : n<3509
  · exact band_3499_3509 (by omega) stop3509 hQ hd
  by_cases stop3519 : n<3519
  · exact band_3509_3519 (by omega) stop3519 hQ hd
  by_cases stop3529 : n<3529
  · exact band_3519_3529 (by omega) stop3529 hQ hd
  by_cases stop3539 : n<3539
  · exact band_3529_3539 (by omega) stop3539 hQ hd
  by_cases stop3549 : n<3549
  · exact band_3539_3549 (by omega) stop3549 hQ hd
  by_cases stop3559 : n<3559
  · exact band_3549_3559 (by omega) stop3559 hQ hd
  by_cases stop3569 : n<3569
  · exact band_3559_3569 (by omega) stop3569 hQ hd
  by_cases stop3579 : n<3579
  · exact band_3569_3579 (by omega) stop3579 hQ hd
  by_cases stop3589 : n<3589
  · exact band_3579_3589 (by omega) stop3589 hQ hd
  by_cases stop3599 : n<3599
  · exact band_3589_3599 (by omega) stop3599 hQ hd
  exact band_3599_3609 (by omega) hi hQ hd
end KihelFarey
