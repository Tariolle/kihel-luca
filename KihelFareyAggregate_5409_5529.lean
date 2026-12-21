module

public import KihelFareyCases_5409_5419
public import KihelFareyCases_5419_5429
public import KihelFareyCases_5429_5439
public import KihelFareyCases_5439_5449
public import KihelFareyCases_5449_5459
public import KihelFareyCases_5459_5469
public import KihelFareyCases_5469_5479
public import KihelFareyCases_5479_5489
public import KihelFareyCases_5489_5499
public import KihelFareyCases_5499_5509
public import KihelFareyCases_5509_5519
public import KihelFareyCases_5519_5529

public section
namespace KihelFarey
theorem band_5409_5529 {n Q y : Nat} (lo : 5409 ≤ n) (hi : n < 5529) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5419 : n<5419
  · exact band_5409_5419 (by omega) stop5419 hQ hd
  by_cases stop5429 : n<5429
  · exact band_5419_5429 (by omega) stop5429 hQ hd
  by_cases stop5439 : n<5439
  · exact band_5429_5439 (by omega) stop5439 hQ hd
  by_cases stop5449 : n<5449
  · exact band_5439_5449 (by omega) stop5449 hQ hd
  by_cases stop5459 : n<5459
  · exact band_5449_5459 (by omega) stop5459 hQ hd
  by_cases stop5469 : n<5469
  · exact band_5459_5469 (by omega) stop5469 hQ hd
  by_cases stop5479 : n<5479
  · exact band_5469_5479 (by omega) stop5479 hQ hd
  by_cases stop5489 : n<5489
  · exact band_5479_5489 (by omega) stop5489 hQ hd
  by_cases stop5499 : n<5499
  · exact band_5489_5499 (by omega) stop5499 hQ hd
  by_cases stop5509 : n<5509
  · exact band_5499_5509 (by omega) stop5509 hQ hd
  by_cases stop5519 : n<5519
  · exact band_5509_5519 (by omega) stop5519 hQ hd
  exact band_5519_5529 (by omega) hi hQ hd
end KihelFarey
