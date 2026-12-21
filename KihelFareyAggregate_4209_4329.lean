module

public import KihelFareyCases_4209_4219
public import KihelFareyCases_4219_4229
public import KihelFareyCases_4229_4239
public import KihelFareyCases_4239_4249
public import KihelFareyCases_4249_4259
public import KihelFareyCases_4259_4269
public import KihelFareyCases_4269_4279
public import KihelFareyCases_4279_4289
public import KihelFareyCases_4289_4299
public import KihelFareyCases_4299_4309
public import KihelFareyCases_4309_4319
public import KihelFareyCases_4319_4329

public section
namespace KihelFarey
theorem band_4209_4329 {n Q y : Nat} (lo : 4209 ≤ n) (hi : n < 4329) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4219 : n<4219
  · exact band_4209_4219 (by omega) stop4219 hQ hd
  by_cases stop4229 : n<4229
  · exact band_4219_4229 (by omega) stop4229 hQ hd
  by_cases stop4239 : n<4239
  · exact band_4229_4239 (by omega) stop4239 hQ hd
  by_cases stop4249 : n<4249
  · exact band_4239_4249 (by omega) stop4249 hQ hd
  by_cases stop4259 : n<4259
  · exact band_4249_4259 (by omega) stop4259 hQ hd
  by_cases stop4269 : n<4269
  · exact band_4259_4269 (by omega) stop4269 hQ hd
  by_cases stop4279 : n<4279
  · exact band_4269_4279 (by omega) stop4279 hQ hd
  by_cases stop4289 : n<4289
  · exact band_4279_4289 (by omega) stop4289 hQ hd
  by_cases stop4299 : n<4299
  · exact band_4289_4299 (by omega) stop4299 hQ hd
  by_cases stop4309 : n<4309
  · exact band_4299_4309 (by omega) stop4309 hQ hd
  by_cases stop4319 : n<4319
  · exact band_4309_4319 (by omega) stop4319 hQ hd
  exact band_4319_4329 (by omega) hi hQ hd
end KihelFarey
