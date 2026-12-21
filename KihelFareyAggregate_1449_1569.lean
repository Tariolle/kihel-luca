module

public import KihelFareyCases_1449_1459
public import KihelFareyCases_1459_1469
public import KihelFareyCases_1469_1479
public import KihelFareyCases_1479_1489
public import KihelFareyCases_1489_1499
public import KihelFareyCases_1499_1509
public import KihelFareyCases_1509_1519
public import KihelFareyCases_1519_1529
public import KihelFareyCases_1529_1539
public import KihelFareyCases_1539_1549
public import KihelFareyCases_1549_1559
public import KihelFareyCases_1559_1569

public section
namespace KihelFarey
theorem band_1449_1569 {n Q y : Nat} (lo : 1449 ≤ n) (hi : n < 1569) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1459 : n<1459
  · exact band_1449_1459 (by omega) stop1459 hQ hd
  by_cases stop1469 : n<1469
  · exact band_1459_1469 (by omega) stop1469 hQ hd
  by_cases stop1479 : n<1479
  · exact band_1469_1479 (by omega) stop1479 hQ hd
  by_cases stop1489 : n<1489
  · exact band_1479_1489 (by omega) stop1489 hQ hd
  by_cases stop1499 : n<1499
  · exact band_1489_1499 (by omega) stop1499 hQ hd
  by_cases stop1509 : n<1509
  · exact band_1499_1509 (by omega) stop1509 hQ hd
  by_cases stop1519 : n<1519
  · exact band_1509_1519 (by omega) stop1519 hQ hd
  by_cases stop1529 : n<1529
  · exact band_1519_1529 (by omega) stop1529 hQ hd
  by_cases stop1539 : n<1539
  · exact band_1529_1539 (by omega) stop1539 hQ hd
  by_cases stop1549 : n<1549
  · exact band_1539_1549 (by omega) stop1549 hQ hd
  by_cases stop1559 : n<1559
  · exact band_1549_1559 (by omega) stop1559 hQ hd
  exact band_1559_1569 (by omega) hi hQ hd
end KihelFarey
