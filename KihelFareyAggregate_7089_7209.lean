module

public import KihelFareyCases_7089_7099
public import KihelFareyCases_7099_7109
public import KihelFareyCases_7109_7119
public import KihelFareyCases_7119_7129
public import KihelFareyCases_7129_7139
public import KihelFareyCases_7139_7149
public import KihelFareyCases_7149_7159
public import KihelFareyCases_7159_7169
public import KihelFareyCases_7169_7179
public import KihelFareyCases_7179_7189
public import KihelFareyCases_7189_7199
public import KihelFareyCases_7199_7209

public section
namespace KihelFarey
theorem band_7089_7209 {n Q y : Nat} (lo : 7089 ≤ n) (hi : n < 7209) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7099 : n<7099
  · exact band_7089_7099 (by omega) stop7099 hQ hd
  by_cases stop7109 : n<7109
  · exact band_7099_7109 (by omega) stop7109 hQ hd
  by_cases stop7119 : n<7119
  · exact band_7109_7119 (by omega) stop7119 hQ hd
  by_cases stop7129 : n<7129
  · exact band_7119_7129 (by omega) stop7129 hQ hd
  by_cases stop7139 : n<7139
  · exact band_7129_7139 (by omega) stop7139 hQ hd
  by_cases stop7149 : n<7149
  · exact band_7139_7149 (by omega) stop7149 hQ hd
  by_cases stop7159 : n<7159
  · exact band_7149_7159 (by omega) stop7159 hQ hd
  by_cases stop7169 : n<7169
  · exact band_7159_7169 (by omega) stop7169 hQ hd
  by_cases stop7179 : n<7179
  · exact band_7169_7179 (by omega) stop7179 hQ hd
  by_cases stop7189 : n<7189
  · exact band_7179_7189 (by omega) stop7189 hQ hd
  by_cases stop7199 : n<7199
  · exact band_7189_7199 (by omega) stop7199 hQ hd
  exact band_7199_7209 (by omega) hi hQ hd
end KihelFarey
