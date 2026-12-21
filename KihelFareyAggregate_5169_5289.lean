module

public import KihelFareyCases_5169_5179
public import KihelFareyCases_5179_5189
public import KihelFareyCases_5189_5199
public import KihelFareyCases_5199_5209
public import KihelFareyCases_5209_5219
public import KihelFareyCases_5219_5229
public import KihelFareyCases_5229_5239
public import KihelFareyCases_5239_5249
public import KihelFareyCases_5249_5259
public import KihelFareyCases_5259_5269
public import KihelFareyCases_5269_5279
public import KihelFareyCases_5279_5289

public section
namespace KihelFarey
theorem band_5169_5289 {n Q y : Nat} (lo : 5169 ≤ n) (hi : n < 5289) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5179 : n<5179
  · exact band_5169_5179 (by omega) stop5179 hQ hd
  by_cases stop5189 : n<5189
  · exact band_5179_5189 (by omega) stop5189 hQ hd
  by_cases stop5199 : n<5199
  · exact band_5189_5199 (by omega) stop5199 hQ hd
  by_cases stop5209 : n<5209
  · exact band_5199_5209 (by omega) stop5209 hQ hd
  by_cases stop5219 : n<5219
  · exact band_5209_5219 (by omega) stop5219 hQ hd
  by_cases stop5229 : n<5229
  · exact band_5219_5229 (by omega) stop5229 hQ hd
  by_cases stop5239 : n<5239
  · exact band_5229_5239 (by omega) stop5239 hQ hd
  by_cases stop5249 : n<5249
  · exact band_5239_5249 (by omega) stop5249 hQ hd
  by_cases stop5259 : n<5259
  · exact band_5249_5259 (by omega) stop5259 hQ hd
  by_cases stop5269 : n<5269
  · exact band_5259_5269 (by omega) stop5269 hQ hd
  by_cases stop5279 : n<5279
  · exact band_5269_5279 (by omega) stop5279 hQ hd
  exact band_5279_5289 (by omega) hi hQ hd
end KihelFarey
