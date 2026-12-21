module

public import KihelFareyCases_4089_4099
public import KihelFareyCases_4099_4109
public import KihelFareyCases_4109_4119
public import KihelFareyCases_4119_4129
public import KihelFareyCases_4129_4139
public import KihelFareyCases_4139_4149
public import KihelFareyCases_4149_4159
public import KihelFareyCases_4159_4169
public import KihelFareyCases_4169_4179
public import KihelFareyCases_4179_4189
public import KihelFareyCases_4189_4199
public import KihelFareyCases_4199_4209

public section
namespace KihelFarey
theorem band_4089_4209 {n Q y : Nat} (lo : 4089 ≤ n) (hi : n < 4209) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4099 : n<4099
  · exact band_4089_4099 (by omega) stop4099 hQ hd
  by_cases stop4109 : n<4109
  · exact band_4099_4109 (by omega) stop4109 hQ hd
  by_cases stop4119 : n<4119
  · exact band_4109_4119 (by omega) stop4119 hQ hd
  by_cases stop4129 : n<4129
  · exact band_4119_4129 (by omega) stop4129 hQ hd
  by_cases stop4139 : n<4139
  · exact band_4129_4139 (by omega) stop4139 hQ hd
  by_cases stop4149 : n<4149
  · exact band_4139_4149 (by omega) stop4149 hQ hd
  by_cases stop4159 : n<4159
  · exact band_4149_4159 (by omega) stop4159 hQ hd
  by_cases stop4169 : n<4169
  · exact band_4159_4169 (by omega) stop4169 hQ hd
  by_cases stop4179 : n<4179
  · exact band_4169_4179 (by omega) stop4179 hQ hd
  by_cases stop4189 : n<4189
  · exact band_4179_4189 (by omega) stop4189 hQ hd
  by_cases stop4199 : n<4199
  · exact band_4189_4199 (by omega) stop4199 hQ hd
  exact band_4199_4209 (by omega) hi hQ hd
end KihelFarey
