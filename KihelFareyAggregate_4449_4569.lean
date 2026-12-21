module

public import KihelFareyCases_4449_4459
public import KihelFareyCases_4459_4469
public import KihelFareyCases_4469_4479
public import KihelFareyCases_4479_4489
public import KihelFareyCases_4489_4499
public import KihelFareyCases_4499_4509
public import KihelFareyCases_4509_4519
public import KihelFareyCases_4519_4529
public import KihelFareyCases_4529_4539
public import KihelFareyCases_4539_4549
public import KihelFareyCases_4549_4559
public import KihelFareyCases_4559_4569

public section
namespace KihelFarey
theorem band_4449_4569 {n Q y : Nat} (lo : 4449 ≤ n) (hi : n < 4569) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4459 : n<4459
  · exact band_4449_4459 (by omega) stop4459 hQ hd
  by_cases stop4469 : n<4469
  · exact band_4459_4469 (by omega) stop4469 hQ hd
  by_cases stop4479 : n<4479
  · exact band_4469_4479 (by omega) stop4479 hQ hd
  by_cases stop4489 : n<4489
  · exact band_4479_4489 (by omega) stop4489 hQ hd
  by_cases stop4499 : n<4499
  · exact band_4489_4499 (by omega) stop4499 hQ hd
  by_cases stop4509 : n<4509
  · exact band_4499_4509 (by omega) stop4509 hQ hd
  by_cases stop4519 : n<4519
  · exact band_4509_4519 (by omega) stop4519 hQ hd
  by_cases stop4529 : n<4529
  · exact band_4519_4529 (by omega) stop4529 hQ hd
  by_cases stop4539 : n<4539
  · exact band_4529_4539 (by omega) stop4539 hQ hd
  by_cases stop4549 : n<4549
  · exact band_4539_4549 (by omega) stop4549 hQ hd
  by_cases stop4559 : n<4559
  · exact band_4549_4559 (by omega) stop4559 hQ hd
  exact band_4559_4569 (by omega) hi hQ hd
end KihelFarey
