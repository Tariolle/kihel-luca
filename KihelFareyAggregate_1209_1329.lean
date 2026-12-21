module

public import KihelFareyCases_1209_1219
public import KihelFareyCases_1219_1229
public import KihelFareyCases_1229_1239
public import KihelFareyCases_1239_1249
public import KihelFareyCases_1249_1259
public import KihelFareyCases_1259_1269
public import KihelFareyCases_1269_1279
public import KihelFareyCases_1279_1289
public import KihelFareyCases_1289_1299
public import KihelFareyCases_1299_1309
public import KihelFareyCases_1309_1319
public import KihelFareyCases_1319_1329

public section
namespace KihelFarey
theorem band_1209_1329 {n Q y : Nat} (lo : 1209 ≤ n) (hi : n < 1329) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1219 : n<1219
  · exact band_1209_1219 (by omega) stop1219 hQ hd
  by_cases stop1229 : n<1229
  · exact band_1219_1229 (by omega) stop1229 hQ hd
  by_cases stop1239 : n<1239
  · exact band_1229_1239 (by omega) stop1239 hQ hd
  by_cases stop1249 : n<1249
  · exact band_1239_1249 (by omega) stop1249 hQ hd
  by_cases stop1259 : n<1259
  · exact band_1249_1259 (by omega) stop1259 hQ hd
  by_cases stop1269 : n<1269
  · exact band_1259_1269 (by omega) stop1269 hQ hd
  by_cases stop1279 : n<1279
  · exact band_1269_1279 (by omega) stop1279 hQ hd
  by_cases stop1289 : n<1289
  · exact band_1279_1289 (by omega) stop1289 hQ hd
  by_cases stop1299 : n<1299
  · exact band_1289_1299 (by omega) stop1299 hQ hd
  by_cases stop1309 : n<1309
  · exact band_1299_1309 (by omega) stop1309 hQ hd
  by_cases stop1319 : n<1319
  · exact band_1309_1319 (by omega) stop1319 hQ hd
  exact band_1319_1329 (by omega) hi hQ hd
end KihelFarey
