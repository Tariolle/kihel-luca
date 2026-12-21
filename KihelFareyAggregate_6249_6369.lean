module

public import KihelFareyCases_6249_6259
public import KihelFareyCases_6259_6269
public import KihelFareyCases_6269_6279
public import KihelFareyCases_6279_6289
public import KihelFareyCases_6289_6299
public import KihelFareyCases_6299_6309
public import KihelFareyCases_6309_6319
public import KihelFareyCases_6319_6329
public import KihelFareyCases_6329_6339
public import KihelFareyCases_6339_6349
public import KihelFareyCases_6349_6359
public import KihelFareyCases_6359_6369

public section
namespace KihelFarey
theorem band_6249_6369 {n Q y : Nat} (lo : 6249 ≤ n) (hi : n < 6369) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6259 : n<6259
  · exact band_6249_6259 (by omega) stop6259 hQ hd
  by_cases stop6269 : n<6269
  · exact band_6259_6269 (by omega) stop6269 hQ hd
  by_cases stop6279 : n<6279
  · exact band_6269_6279 (by omega) stop6279 hQ hd
  by_cases stop6289 : n<6289
  · exact band_6279_6289 (by omega) stop6289 hQ hd
  by_cases stop6299 : n<6299
  · exact band_6289_6299 (by omega) stop6299 hQ hd
  by_cases stop6309 : n<6309
  · exact band_6299_6309 (by omega) stop6309 hQ hd
  by_cases stop6319 : n<6319
  · exact band_6309_6319 (by omega) stop6319 hQ hd
  by_cases stop6329 : n<6329
  · exact band_6319_6329 (by omega) stop6329 hQ hd
  by_cases stop6339 : n<6339
  · exact band_6329_6339 (by omega) stop6339 hQ hd
  by_cases stop6349 : n<6349
  · exact band_6339_6349 (by omega) stop6349 hQ hd
  by_cases stop6359 : n<6359
  · exact band_6349_6359 (by omega) stop6359 hQ hd
  exact band_6359_6369 (by omega) hi hQ hd
end KihelFarey
