module

public import KihelFareyCases_2409_2419
public import KihelFareyCases_2419_2429
public import KihelFareyCases_2429_2439
public import KihelFareyCases_2439_2449
public import KihelFareyCases_2449_2459
public import KihelFareyCases_2459_2469
public import KihelFareyCases_2469_2479
public import KihelFareyCases_2479_2489
public import KihelFareyCases_2489_2499
public import KihelFareyCases_2499_2509
public import KihelFareyCases_2509_2519
public import KihelFareyCases_2519_2529

public section
namespace KihelFarey
theorem band_2409_2529 {n Q y : Nat} (lo : 2409 ≤ n) (hi : n < 2529) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop2419 : n<2419
  · exact band_2409_2419 (by omega) stop2419 hQ hd
  by_cases stop2429 : n<2429
  · exact band_2419_2429 (by omega) stop2429 hQ hd
  by_cases stop2439 : n<2439
  · exact band_2429_2439 (by omega) stop2439 hQ hd
  by_cases stop2449 : n<2449
  · exact band_2439_2449 (by omega) stop2449 hQ hd
  by_cases stop2459 : n<2459
  · exact band_2449_2459 (by omega) stop2459 hQ hd
  by_cases stop2469 : n<2469
  · exact band_2459_2469 (by omega) stop2469 hQ hd
  by_cases stop2479 : n<2479
  · exact band_2469_2479 (by omega) stop2479 hQ hd
  by_cases stop2489 : n<2489
  · exact band_2479_2489 (by omega) stop2489 hQ hd
  by_cases stop2499 : n<2499
  · exact band_2489_2499 (by omega) stop2499 hQ hd
  by_cases stop2509 : n<2509
  · exact band_2499_2509 (by omega) stop2509 hQ hd
  by_cases stop2519 : n<2519
  · exact band_2509_2519 (by omega) stop2519 hQ hd
  exact band_2519_2529 (by omega) hi hQ hd
end KihelFarey
