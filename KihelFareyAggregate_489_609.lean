module

public import KihelFareyCases_489_499
public import KihelFareyCases_499_509
public import KihelFareyCases_509_519
public import KihelFareyCases_519_529
public import KihelFareyCases_529_539
public import KihelFareyCases_539_549
public import KihelFareyCases_549_559
public import KihelFareyCases_559_569
public import KihelFareyCases_569_579
public import KihelFareyCases_579_589
public import KihelFareyCases_589_599
public import KihelFareyCases_599_609

public section
namespace KihelFarey
theorem band_489_609 {n Q y : Nat} (lo : 489 ≤ n) (hi : n < 609) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop499 : n<499
  · exact band_489_499 (by omega) stop499 hQ hd
  by_cases stop509 : n<509
  · exact band_499_509 (by omega) stop509 hQ hd
  by_cases stop519 : n<519
  · exact band_509_519 (by omega) stop519 hQ hd
  by_cases stop529 : n<529
  · exact band_519_529 (by omega) stop529 hQ hd
  by_cases stop539 : n<539
  · exact band_529_539 (by omega) stop539 hQ hd
  by_cases stop549 : n<549
  · exact band_539_549 (by omega) stop549 hQ hd
  by_cases stop559 : n<559
  · exact band_549_559 (by omega) stop559 hQ hd
  by_cases stop569 : n<569
  · exact band_559_569 (by omega) stop569 hQ hd
  by_cases stop579 : n<579
  · exact band_569_579 (by omega) stop579 hQ hd
  by_cases stop589 : n<589
  · exact band_579_589 (by omega) stop589 hQ hd
  by_cases stop599 : n<599
  · exact band_589_599 (by omega) stop599 hQ hd
  exact band_599_609 (by omega) hi hQ hd
end KihelFarey
