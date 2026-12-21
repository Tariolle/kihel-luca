module

public import KihelFareyCases_129_139
public import KihelFareyCases_139_149
public import KihelFareyCases_149_159
public import KihelFareyCases_159_169
public import KihelFareyCases_169_179
public import KihelFareyCases_179_189
public import KihelFareyCases_189_199
public import KihelFareyCases_199_209
public import KihelFareyCases_209_219
public import KihelFareyCases_219_229
public import KihelFareyCases_229_239
public import KihelFareyCases_239_249

public section
namespace KihelFarey
theorem band_129_249 {n Q y : Nat} (lo : 129 ≤ n) (hi : n < 249) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop139 : n<139
  · exact band_129_139 (by omega) stop139 hQ hd
  by_cases stop149 : n<149
  · exact band_139_149 (by omega) stop149 hQ hd
  by_cases stop159 : n<159
  · exact band_149_159 (by omega) stop159 hQ hd
  by_cases stop169 : n<169
  · exact band_159_169 (by omega) stop169 hQ hd
  by_cases stop179 : n<179
  · exact band_169_179 (by omega) stop179 hQ hd
  by_cases stop189 : n<189
  · exact band_179_189 (by omega) stop189 hQ hd
  by_cases stop199 : n<199
  · exact band_189_199 (by omega) stop199 hQ hd
  by_cases stop209 : n<209
  · exact band_199_209 (by omega) stop209 hQ hd
  by_cases stop219 : n<219
  · exact band_209_219 (by omega) stop219 hQ hd
  by_cases stop229 : n<229
  · exact band_219_229 (by omega) stop229 hQ hd
  by_cases stop239 : n<239
  · exact band_229_239 (by omega) stop239 hQ hd
  exact band_239_249 (by omega) hi hQ hd
end KihelFarey
