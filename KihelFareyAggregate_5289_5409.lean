module

public import KihelFareyCases_5289_5299
public import KihelFareyCases_5299_5309
public import KihelFareyCases_5309_5319
public import KihelFareyCases_5319_5329
public import KihelFareyCases_5329_5339
public import KihelFareyCases_5339_5349
public import KihelFareyCases_5349_5359
public import KihelFareyCases_5359_5369
public import KihelFareyCases_5369_5379
public import KihelFareyCases_5379_5389
public import KihelFareyCases_5389_5399
public import KihelFareyCases_5399_5409

public section
namespace KihelFarey
theorem band_5289_5409 {n Q y : Nat} (lo : 5289 ≤ n) (hi : n < 5409) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5299 : n<5299
  · exact band_5289_5299 (by omega) stop5299 hQ hd
  by_cases stop5309 : n<5309
  · exact band_5299_5309 (by omega) stop5309 hQ hd
  by_cases stop5319 : n<5319
  · exact band_5309_5319 (by omega) stop5319 hQ hd
  by_cases stop5329 : n<5329
  · exact band_5319_5329 (by omega) stop5329 hQ hd
  by_cases stop5339 : n<5339
  · exact band_5329_5339 (by omega) stop5339 hQ hd
  by_cases stop5349 : n<5349
  · exact band_5339_5349 (by omega) stop5349 hQ hd
  by_cases stop5359 : n<5359
  · exact band_5349_5359 (by omega) stop5359 hQ hd
  by_cases stop5369 : n<5369
  · exact band_5359_5369 (by omega) stop5369 hQ hd
  by_cases stop5379 : n<5379
  · exact band_5369_5379 (by omega) stop5379 hQ hd
  by_cases stop5389 : n<5389
  · exact band_5379_5389 (by omega) stop5389 hQ hd
  by_cases stop5399 : n<5399
  · exact band_5389_5399 (by omega) stop5399 hQ hd
  exact band_5399_5409 (by omega) hi hQ hd
end KihelFarey
