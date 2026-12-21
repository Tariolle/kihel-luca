module

public import KihelFareyCases_6129_6139
public import KihelFareyCases_6139_6149
public import KihelFareyCases_6149_6159
public import KihelFareyCases_6159_6169
public import KihelFareyCases_6169_6179
public import KihelFareyCases_6179_6189
public import KihelFareyCases_6189_6199
public import KihelFareyCases_6199_6209
public import KihelFareyCases_6209_6219
public import KihelFareyCases_6219_6229
public import KihelFareyCases_6229_6239
public import KihelFareyCases_6239_6249

public section
namespace KihelFarey
theorem band_6129_6249 {n Q y : Nat} (lo : 6129 ≤ n) (hi : n < 6249) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6139 : n<6139
  · exact band_6129_6139 (by omega) stop6139 hQ hd
  by_cases stop6149 : n<6149
  · exact band_6139_6149 (by omega) stop6149 hQ hd
  by_cases stop6159 : n<6159
  · exact band_6149_6159 (by omega) stop6159 hQ hd
  by_cases stop6169 : n<6169
  · exact band_6159_6169 (by omega) stop6169 hQ hd
  by_cases stop6179 : n<6179
  · exact band_6169_6179 (by omega) stop6179 hQ hd
  by_cases stop6189 : n<6189
  · exact band_6179_6189 (by omega) stop6189 hQ hd
  by_cases stop6199 : n<6199
  · exact band_6189_6199 (by omega) stop6199 hQ hd
  by_cases stop6209 : n<6209
  · exact band_6199_6209 (by omega) stop6209 hQ hd
  by_cases stop6219 : n<6219
  · exact band_6209_6219 (by omega) stop6219 hQ hd
  by_cases stop6229 : n<6229
  · exact band_6219_6229 (by omega) stop6229 hQ hd
  by_cases stop6239 : n<6239
  · exact band_6229_6239 (by omega) stop6239 hQ hd
  exact band_6239_6249 (by omega) hi hQ hd
end KihelFarey
