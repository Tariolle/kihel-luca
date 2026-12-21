module

public import KihelFareyCases_3249_3259
public import KihelFareyCases_3259_3269
public import KihelFareyCases_3269_3279
public import KihelFareyCases_3279_3289
public import KihelFareyCases_3289_3299
public import KihelFareyCases_3299_3309
public import KihelFareyCases_3309_3319
public import KihelFareyCases_3319_3329
public import KihelFareyCases_3329_3339
public import KihelFareyCases_3339_3349
public import KihelFareyCases_3349_3359
public import KihelFareyCases_3359_3369

public section
namespace KihelFarey
theorem band_3249_3369 {n Q y : Nat} (lo : 3249 ≤ n) (hi : n < 3369) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3259 : n<3259
  · exact band_3249_3259 (by omega) stop3259 hQ hd
  by_cases stop3269 : n<3269
  · exact band_3259_3269 (by omega) stop3269 hQ hd
  by_cases stop3279 : n<3279
  · exact band_3269_3279 (by omega) stop3279 hQ hd
  by_cases stop3289 : n<3289
  · exact band_3279_3289 (by omega) stop3289 hQ hd
  by_cases stop3299 : n<3299
  · exact band_3289_3299 (by omega) stop3299 hQ hd
  by_cases stop3309 : n<3309
  · exact band_3299_3309 (by omega) stop3309 hQ hd
  by_cases stop3319 : n<3319
  · exact band_3309_3319 (by omega) stop3319 hQ hd
  by_cases stop3329 : n<3329
  · exact band_3319_3329 (by omega) stop3329 hQ hd
  by_cases stop3339 : n<3339
  · exact band_3329_3339 (by omega) stop3339 hQ hd
  by_cases stop3349 : n<3349
  · exact band_3339_3349 (by omega) stop3349 hQ hd
  by_cases stop3359 : n<3359
  · exact band_3349_3359 (by omega) stop3359 hQ hd
  exact band_3359_3369 (by omega) hi hQ hd
end KihelFarey
