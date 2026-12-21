module

public import KihelFareyCases_2049_2059
public import KihelFareyCases_2059_2069
public import KihelFareyCases_2069_2079
public import KihelFareyCases_2079_2089
public import KihelFareyCases_2089_2099
public import KihelFareyCases_2099_2109
public import KihelFareyCases_2109_2119
public import KihelFareyCases_2119_2129
public import KihelFareyCases_2129_2139
public import KihelFareyCases_2139_2149
public import KihelFareyCases_2149_2159
public import KihelFareyCases_2159_2169

public section
namespace KihelFarey
theorem band_2049_2169 {n Q y : Nat} (lo : 2049 ≤ n) (hi : n < 2169) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop2059 : n<2059
  · exact band_2049_2059 (by omega) stop2059 hQ hd
  by_cases stop2069 : n<2069
  · exact band_2059_2069 (by omega) stop2069 hQ hd
  by_cases stop2079 : n<2079
  · exact band_2069_2079 (by omega) stop2079 hQ hd
  by_cases stop2089 : n<2089
  · exact band_2079_2089 (by omega) stop2089 hQ hd
  by_cases stop2099 : n<2099
  · exact band_2089_2099 (by omega) stop2099 hQ hd
  by_cases stop2109 : n<2109
  · exact band_2099_2109 (by omega) stop2109 hQ hd
  by_cases stop2119 : n<2119
  · exact band_2109_2119 (by omega) stop2119 hQ hd
  by_cases stop2129 : n<2129
  · exact band_2119_2129 (by omega) stop2129 hQ hd
  by_cases stop2139 : n<2139
  · exact band_2129_2139 (by omega) stop2139 hQ hd
  by_cases stop2149 : n<2149
  · exact band_2139_2149 (by omega) stop2149 hQ hd
  by_cases stop2159 : n<2159
  · exact band_2149_2159 (by omega) stop2159 hQ hd
  exact band_2159_2169 (by omega) hi hQ hd
end KihelFarey
