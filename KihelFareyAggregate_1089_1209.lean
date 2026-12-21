module

public import KihelFareyCases_1089_1099
public import KihelFareyCases_1099_1109
public import KihelFareyCases_1109_1119
public import KihelFareyCases_1119_1129
public import KihelFareyCases_1129_1139
public import KihelFareyCases_1139_1149
public import KihelFareyCases_1149_1159
public import KihelFareyCases_1159_1169
public import KihelFareyCases_1169_1179
public import KihelFareyCases_1179_1189
public import KihelFareyCases_1189_1199
public import KihelFareyCases_1199_1209

public section
namespace KihelFarey
theorem band_1089_1209 {n Q y : Nat} (lo : 1089 ≤ n) (hi : n < 1209) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1099 : n<1099
  · exact band_1089_1099 (by omega) stop1099 hQ hd
  by_cases stop1109 : n<1109
  · exact band_1099_1109 (by omega) stop1109 hQ hd
  by_cases stop1119 : n<1119
  · exact band_1109_1119 (by omega) stop1119 hQ hd
  by_cases stop1129 : n<1129
  · exact band_1119_1129 (by omega) stop1129 hQ hd
  by_cases stop1139 : n<1139
  · exact band_1129_1139 (by omega) stop1139 hQ hd
  by_cases stop1149 : n<1149
  · exact band_1139_1149 (by omega) stop1149 hQ hd
  by_cases stop1159 : n<1159
  · exact band_1149_1159 (by omega) stop1159 hQ hd
  by_cases stop1169 : n<1169
  · exact band_1159_1169 (by omega) stop1169 hQ hd
  by_cases stop1179 : n<1179
  · exact band_1169_1179 (by omega) stop1179 hQ hd
  by_cases stop1189 : n<1189
  · exact band_1179_1189 (by omega) stop1189 hQ hd
  by_cases stop1199 : n<1199
  · exact band_1189_1199 (by omega) stop1199 hQ hd
  exact band_1199_1209 (by omega) hi hQ hd
end KihelFarey
