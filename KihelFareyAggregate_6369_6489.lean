module

public import KihelFareyCases_6369_6379
public import KihelFareyCases_6379_6389
public import KihelFareyCases_6389_6399
public import KihelFareyCases_6399_6409
public import KihelFareyCases_6409_6419
public import KihelFareyCases_6419_6429
public import KihelFareyCases_6429_6439
public import KihelFareyCases_6439_6449
public import KihelFareyCases_6449_6459
public import KihelFareyCases_6459_6469
public import KihelFareyCases_6469_6479
public import KihelFareyCases_6479_6489

public section
namespace KihelFarey
theorem band_6369_6489 {n Q y : Nat} (lo : 6369 ≤ n) (hi : n < 6489) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6379 : n<6379
  · exact band_6369_6379 (by omega) stop6379 hQ hd
  by_cases stop6389 : n<6389
  · exact band_6379_6389 (by omega) stop6389 hQ hd
  by_cases stop6399 : n<6399
  · exact band_6389_6399 (by omega) stop6399 hQ hd
  by_cases stop6409 : n<6409
  · exact band_6399_6409 (by omega) stop6409 hQ hd
  by_cases stop6419 : n<6419
  · exact band_6409_6419 (by omega) stop6419 hQ hd
  by_cases stop6429 : n<6429
  · exact band_6419_6429 (by omega) stop6429 hQ hd
  by_cases stop6439 : n<6439
  · exact band_6429_6439 (by omega) stop6439 hQ hd
  by_cases stop6449 : n<6449
  · exact band_6439_6449 (by omega) stop6449 hQ hd
  by_cases stop6459 : n<6459
  · exact band_6449_6459 (by omega) stop6459 hQ hd
  by_cases stop6469 : n<6469
  · exact band_6459_6469 (by omega) stop6469 hQ hd
  by_cases stop6479 : n<6479
  · exact band_6469_6479 (by omega) stop6479 hQ hd
  exact band_6479_6489 (by omega) hi hQ hd
end KihelFarey
