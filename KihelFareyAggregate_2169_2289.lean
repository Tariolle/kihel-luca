module

public import KihelFareyCases_2169_2179
public import KihelFareyCases_2179_2189
public import KihelFareyCases_2189_2199
public import KihelFareyCases_2199_2209
public import KihelFareyCases_2209_2219
public import KihelFareyCases_2219_2229
public import KihelFareyCases_2229_2239
public import KihelFareyCases_2239_2249
public import KihelFareyCases_2249_2259
public import KihelFareyCases_2259_2269
public import KihelFareyCases_2269_2279
public import KihelFareyCases_2279_2289

public section
namespace KihelFarey
theorem band_2169_2289 {n Q y : Nat} (lo : 2169 ≤ n) (hi : n < 2289) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop2179 : n<2179
  · exact band_2169_2179 (by omega) stop2179 hQ hd
  by_cases stop2189 : n<2189
  · exact band_2179_2189 (by omega) stop2189 hQ hd
  by_cases stop2199 : n<2199
  · exact band_2189_2199 (by omega) stop2199 hQ hd
  by_cases stop2209 : n<2209
  · exact band_2199_2209 (by omega) stop2209 hQ hd
  by_cases stop2219 : n<2219
  · exact band_2209_2219 (by omega) stop2219 hQ hd
  by_cases stop2229 : n<2229
  · exact band_2219_2229 (by omega) stop2229 hQ hd
  by_cases stop2239 : n<2239
  · exact band_2229_2239 (by omega) stop2239 hQ hd
  by_cases stop2249 : n<2249
  · exact band_2239_2249 (by omega) stop2249 hQ hd
  by_cases stop2259 : n<2259
  · exact band_2249_2259 (by omega) stop2259 hQ hd
  by_cases stop2269 : n<2269
  · exact band_2259_2269 (by omega) stop2269 hQ hd
  by_cases stop2279 : n<2279
  · exact band_2269_2279 (by omega) stop2279 hQ hd
  exact band_2279_2289 (by omega) hi hQ hd
end KihelFarey
