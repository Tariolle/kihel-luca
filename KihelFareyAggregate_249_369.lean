module

public import KihelFareyCases_249_259
public import KihelFareyCases_259_269
public import KihelFareyCases_269_279
public import KihelFareyCases_279_289
public import KihelFareyCases_289_299
public import KihelFareyCases_299_309
public import KihelFareyCases_309_319
public import KihelFareyCases_319_329
public import KihelFareyCases_329_339
public import KihelFareyCases_339_349
public import KihelFareyCases_349_359
public import KihelFareyCases_359_369

public section
namespace KihelFarey
theorem band_249_369 {n Q y : Nat} (lo : 249 ≤ n) (hi : n < 369) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop259 : n<259
  · exact band_249_259 (by omega) stop259 hQ hd
  by_cases stop269 : n<269
  · exact band_259_269 (by omega) stop269 hQ hd
  by_cases stop279 : n<279
  · exact band_269_279 (by omega) stop279 hQ hd
  by_cases stop289 : n<289
  · exact band_279_289 (by omega) stop289 hQ hd
  by_cases stop299 : n<299
  · exact band_289_299 (by omega) stop299 hQ hd
  by_cases stop309 : n<309
  · exact band_299_309 (by omega) stop309 hQ hd
  by_cases stop319 : n<319
  · exact band_309_319 (by omega) stop319 hQ hd
  by_cases stop329 : n<329
  · exact band_319_329 (by omega) stop329 hQ hd
  by_cases stop339 : n<339
  · exact band_329_339 (by omega) stop339 hQ hd
  by_cases stop349 : n<349
  · exact band_339_349 (by omega) stop349 hQ hd
  by_cases stop359 : n<359
  · exact band_349_359 (by omega) stop359 hQ hd
  exact band_359_369 (by omega) hi hQ hd
end KihelFarey
