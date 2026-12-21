module

public import KihelFareyCases_3129_3139
public import KihelFareyCases_3139_3149
public import KihelFareyCases_3149_3159
public import KihelFareyCases_3159_3169
public import KihelFareyCases_3169_3179
public import KihelFareyCases_3179_3189
public import KihelFareyCases_3189_3199
public import KihelFareyCases_3199_3209
public import KihelFareyCases_3209_3219
public import KihelFareyCases_3219_3229
public import KihelFareyCases_3229_3239
public import KihelFareyCases_3239_3249

public section
namespace KihelFarey
theorem band_3129_3249 {n Q y : Nat} (lo : 3129 ≤ n) (hi : n < 3249) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3139 : n<3139
  · exact band_3129_3139 (by omega) stop3139 hQ hd
  by_cases stop3149 : n<3149
  · exact band_3139_3149 (by omega) stop3149 hQ hd
  by_cases stop3159 : n<3159
  · exact band_3149_3159 (by omega) stop3159 hQ hd
  by_cases stop3169 : n<3169
  · exact band_3159_3169 (by omega) stop3169 hQ hd
  by_cases stop3179 : n<3179
  · exact band_3169_3179 (by omega) stop3179 hQ hd
  by_cases stop3189 : n<3189
  · exact band_3179_3189 (by omega) stop3189 hQ hd
  by_cases stop3199 : n<3199
  · exact band_3189_3199 (by omega) stop3199 hQ hd
  by_cases stop3209 : n<3209
  · exact band_3199_3209 (by omega) stop3209 hQ hd
  by_cases stop3219 : n<3219
  · exact band_3209_3219 (by omega) stop3219 hQ hd
  by_cases stop3229 : n<3229
  · exact band_3219_3229 (by omega) stop3229 hQ hd
  by_cases stop3239 : n<3239
  · exact band_3229_3239 (by omega) stop3239 hQ hd
  exact band_3239_3249 (by omega) hi hQ hd
end KihelFarey
