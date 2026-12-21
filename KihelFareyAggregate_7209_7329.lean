module

public import KihelFareyCases_7209_7219
public import KihelFareyCases_7219_7229
public import KihelFareyCases_7229_7239
public import KihelFareyCases_7239_7249
public import KihelFareyCases_7249_7259
public import KihelFareyCases_7259_7269
public import KihelFareyCases_7269_7279
public import KihelFareyCases_7279_7289
public import KihelFareyCases_7289_7299
public import KihelFareyCases_7299_7309
public import KihelFareyCases_7309_7319
public import KihelFareyCases_7319_7329

public section
namespace KihelFarey
theorem band_7209_7329 {n Q y : Nat} (lo : 7209 ≤ n) (hi : n < 7329) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7219 : n<7219
  · exact band_7209_7219 (by omega) stop7219 hQ hd
  by_cases stop7229 : n<7229
  · exact band_7219_7229 (by omega) stop7229 hQ hd
  by_cases stop7239 : n<7239
  · exact band_7229_7239 (by omega) stop7239 hQ hd
  by_cases stop7249 : n<7249
  · exact band_7239_7249 (by omega) stop7249 hQ hd
  by_cases stop7259 : n<7259
  · exact band_7249_7259 (by omega) stop7259 hQ hd
  by_cases stop7269 : n<7269
  · exact band_7259_7269 (by omega) stop7269 hQ hd
  by_cases stop7279 : n<7279
  · exact band_7269_7279 (by omega) stop7279 hQ hd
  by_cases stop7289 : n<7289
  · exact band_7279_7289 (by omega) stop7289 hQ hd
  by_cases stop7299 : n<7299
  · exact band_7289_7299 (by omega) stop7299 hQ hd
  by_cases stop7309 : n<7309
  · exact band_7299_7309 (by omega) stop7309 hQ hd
  by_cases stop7319 : n<7319
  · exact band_7309_7319 (by omega) stop7319 hQ hd
  exact band_7319_7329 (by omega) hi hQ hd
end KihelFarey
