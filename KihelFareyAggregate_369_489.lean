module

public import KihelFareyCases_369_379
public import KihelFareyCases_379_389
public import KihelFareyCases_389_399
public import KihelFareyCases_399_409
public import KihelFareyCases_409_419
public import KihelFareyCases_419_429
public import KihelFareyCases_429_439
public import KihelFareyCases_439_449
public import KihelFareyCases_449_459
public import KihelFareyCases_459_469
public import KihelFareyCases_469_479
public import KihelFareyCases_479_489

public section
namespace KihelFarey
theorem band_369_489 {n Q y : Nat} (lo : 369 ≤ n) (hi : n < 489) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop379 : n<379
  · exact band_369_379 (by omega) stop379 hQ hd
  by_cases stop389 : n<389
  · exact band_379_389 (by omega) stop389 hQ hd
  by_cases stop399 : n<399
  · exact band_389_399 (by omega) stop399 hQ hd
  by_cases stop409 : n<409
  · exact band_399_409 (by omega) stop409 hQ hd
  by_cases stop419 : n<419
  · exact band_409_419 (by omega) stop419 hQ hd
  by_cases stop429 : n<429
  · exact band_419_429 (by omega) stop429 hQ hd
  by_cases stop439 : n<439
  · exact band_429_439 (by omega) stop439 hQ hd
  by_cases stop449 : n<449
  · exact band_439_449 (by omega) stop449 hQ hd
  by_cases stop459 : n<459
  · exact band_449_459 (by omega) stop459 hQ hd
  by_cases stop469 : n<469
  · exact band_459_469 (by omega) stop469 hQ hd
  by_cases stop479 : n<479
  · exact band_469_479 (by omega) stop479 hQ hd
  exact band_479_489 (by omega) hi hQ hd
end KihelFarey
