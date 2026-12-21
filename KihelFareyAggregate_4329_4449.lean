module

public import KihelFareyCases_4329_4339
public import KihelFareyCases_4339_4349
public import KihelFareyCases_4349_4359
public import KihelFareyCases_4359_4369
public import KihelFareyCases_4369_4379
public import KihelFareyCases_4379_4389
public import KihelFareyCases_4389_4399
public import KihelFareyCases_4399_4409
public import KihelFareyCases_4409_4419
public import KihelFareyCases_4419_4429
public import KihelFareyCases_4429_4439
public import KihelFareyCases_4439_4449

public section
namespace KihelFarey
theorem band_4329_4449 {n Q y : Nat} (lo : 4329 ≤ n) (hi : n < 4449) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4339 : n<4339
  · exact band_4329_4339 (by omega) stop4339 hQ hd
  by_cases stop4349 : n<4349
  · exact band_4339_4349 (by omega) stop4349 hQ hd
  by_cases stop4359 : n<4359
  · exact band_4349_4359 (by omega) stop4359 hQ hd
  by_cases stop4369 : n<4369
  · exact band_4359_4369 (by omega) stop4369 hQ hd
  by_cases stop4379 : n<4379
  · exact band_4369_4379 (by omega) stop4379 hQ hd
  by_cases stop4389 : n<4389
  · exact band_4379_4389 (by omega) stop4389 hQ hd
  by_cases stop4399 : n<4399
  · exact band_4389_4399 (by omega) stop4399 hQ hd
  by_cases stop4409 : n<4409
  · exact band_4399_4409 (by omega) stop4409 hQ hd
  by_cases stop4419 : n<4419
  · exact band_4409_4419 (by omega) stop4419 hQ hd
  by_cases stop4429 : n<4429
  · exact band_4419_4429 (by omega) stop4429 hQ hd
  by_cases stop4439 : n<4439
  · exact band_4429_4439 (by omega) stop4439 hQ hd
  exact band_4439_4449 (by omega) hi hQ hd
end KihelFarey
