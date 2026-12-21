module

public import KihelFareyCases_2289_2299
public import KihelFareyCases_2299_2309
public import KihelFareyCases_2309_2319
public import KihelFareyCases_2319_2329
public import KihelFareyCases_2329_2339
public import KihelFareyCases_2339_2349
public import KihelFareyCases_2349_2359
public import KihelFareyCases_2359_2369
public import KihelFareyCases_2369_2379
public import KihelFareyCases_2379_2389
public import KihelFareyCases_2389_2399
public import KihelFareyCases_2399_2409

public section
namespace KihelFarey
theorem band_2289_2409 {n Q y : Nat} (lo : 2289 ≤ n) (hi : n < 2409) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop2299 : n<2299
  · exact band_2289_2299 (by omega) stop2299 hQ hd
  by_cases stop2309 : n<2309
  · exact band_2299_2309 (by omega) stop2309 hQ hd
  by_cases stop2319 : n<2319
  · exact band_2309_2319 (by omega) stop2319 hQ hd
  by_cases stop2329 : n<2329
  · exact band_2319_2329 (by omega) stop2329 hQ hd
  by_cases stop2339 : n<2339
  · exact band_2329_2339 (by omega) stop2339 hQ hd
  by_cases stop2349 : n<2349
  · exact band_2339_2349 (by omega) stop2349 hQ hd
  by_cases stop2359 : n<2359
  · exact band_2349_2359 (by omega) stop2359 hQ hd
  by_cases stop2369 : n<2369
  · exact band_2359_2369 (by omega) stop2369 hQ hd
  by_cases stop2379 : n<2379
  · exact band_2369_2379 (by omega) stop2379 hQ hd
  by_cases stop2389 : n<2389
  · exact band_2379_2389 (by omega) stop2389 hQ hd
  by_cases stop2399 : n<2399
  · exact band_2389_2399 (by omega) stop2399 hQ hd
  exact band_2399_2409 (by omega) hi hQ hd
end KihelFarey
