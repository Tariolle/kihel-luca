module

public import KihelFareyCases_3369_3379
public import KihelFareyCases_3379_3389
public import KihelFareyCases_3389_3399
public import KihelFareyCases_3399_3409
public import KihelFareyCases_3409_3419
public import KihelFareyCases_3419_3429
public import KihelFareyCases_3429_3439
public import KihelFareyCases_3439_3449
public import KihelFareyCases_3449_3459
public import KihelFareyCases_3459_3469
public import KihelFareyCases_3469_3479
public import KihelFareyCases_3479_3489

public section
namespace KihelFarey
theorem band_3369_3489 {n Q y : Nat} (lo : 3369 ≤ n) (hi : n < 3489) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3379 : n<3379
  · exact band_3369_3379 (by omega) stop3379 hQ hd
  by_cases stop3389 : n<3389
  · exact band_3379_3389 (by omega) stop3389 hQ hd
  by_cases stop3399 : n<3399
  · exact band_3389_3399 (by omega) stop3399 hQ hd
  by_cases stop3409 : n<3409
  · exact band_3399_3409 (by omega) stop3409 hQ hd
  by_cases stop3419 : n<3419
  · exact band_3409_3419 (by omega) stop3419 hQ hd
  by_cases stop3429 : n<3429
  · exact band_3419_3429 (by omega) stop3429 hQ hd
  by_cases stop3439 : n<3439
  · exact band_3429_3439 (by omega) stop3439 hQ hd
  by_cases stop3449 : n<3449
  · exact band_3439_3449 (by omega) stop3449 hQ hd
  by_cases stop3459 : n<3459
  · exact band_3449_3459 (by omega) stop3459 hQ hd
  by_cases stop3469 : n<3469
  · exact band_3459_3469 (by omega) stop3469 hQ hd
  by_cases stop3479 : n<3479
  · exact band_3469_3479 (by omega) stop3479 hQ hd
  exact band_3479_3489 (by omega) hi hQ hd
end KihelFarey
