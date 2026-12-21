module

public import KihelFareyCases_6489_6499
public import KihelFareyCases_6499_6509
public import KihelFareyCases_6509_6519
public import KihelFareyCases_6519_6529
public import KihelFareyCases_6529_6539
public import KihelFareyCases_6539_6549
public import KihelFareyCases_6549_6559
public import KihelFareyCases_6559_6569
public import KihelFareyCases_6569_6579
public import KihelFareyCases_6579_6589
public import KihelFareyCases_6589_6599
public import KihelFareyCases_6599_6609

public section
namespace KihelFarey
theorem band_6489_6609 {n Q y : Nat} (lo : 6489 ≤ n) (hi : n < 6609) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6499 : n<6499
  · exact band_6489_6499 (by omega) stop6499 hQ hd
  by_cases stop6509 : n<6509
  · exact band_6499_6509 (by omega) stop6509 hQ hd
  by_cases stop6519 : n<6519
  · exact band_6509_6519 (by omega) stop6519 hQ hd
  by_cases stop6529 : n<6529
  · exact band_6519_6529 (by omega) stop6529 hQ hd
  by_cases stop6539 : n<6539
  · exact band_6529_6539 (by omega) stop6539 hQ hd
  by_cases stop6549 : n<6549
  · exact band_6539_6549 (by omega) stop6549 hQ hd
  by_cases stop6559 : n<6559
  · exact band_6549_6559 (by omega) stop6559 hQ hd
  by_cases stop6569 : n<6569
  · exact band_6559_6569 (by omega) stop6569 hQ hd
  by_cases stop6579 : n<6579
  · exact band_6569_6579 (by omega) stop6579 hQ hd
  by_cases stop6589 : n<6589
  · exact band_6579_6589 (by omega) stop6589 hQ hd
  by_cases stop6599 : n<6599
  · exact band_6589_6599 (by omega) stop6599 hQ hd
  exact band_6599_6609 (by omega) hi hQ hd
end KihelFarey
