module

public import KihelFareyCases_5049_5059
public import KihelFareyCases_5059_5069
public import KihelFareyCases_5069_5079
public import KihelFareyCases_5079_5089
public import KihelFareyCases_5089_5099
public import KihelFareyCases_5099_5109
public import KihelFareyCases_5109_5119
public import KihelFareyCases_5119_5129
public import KihelFareyCases_5129_5139
public import KihelFareyCases_5139_5149
public import KihelFareyCases_5149_5159
public import KihelFareyCases_5159_5169

public section
namespace KihelFarey
theorem band_5049_5169 {n Q y : Nat} (lo : 5049 ≤ n) (hi : n < 5169) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5059 : n<5059
  · exact band_5049_5059 (by omega) stop5059 hQ hd
  by_cases stop5069 : n<5069
  · exact band_5059_5069 (by omega) stop5069 hQ hd
  by_cases stop5079 : n<5079
  · exact band_5069_5079 (by omega) stop5079 hQ hd
  by_cases stop5089 : n<5089
  · exact band_5079_5089 (by omega) stop5089 hQ hd
  by_cases stop5099 : n<5099
  · exact band_5089_5099 (by omega) stop5099 hQ hd
  by_cases stop5109 : n<5109
  · exact band_5099_5109 (by omega) stop5109 hQ hd
  by_cases stop5119 : n<5119
  · exact band_5109_5119 (by omega) stop5119 hQ hd
  by_cases stop5129 : n<5129
  · exact band_5119_5129 (by omega) stop5129 hQ hd
  by_cases stop5139 : n<5139
  · exact band_5129_5139 (by omega) stop5139 hQ hd
  by_cases stop5149 : n<5149
  · exact band_5139_5149 (by omega) stop5149 hQ hd
  by_cases stop5159 : n<5159
  · exact band_5149_5159 (by omega) stop5159 hQ hd
  exact band_5159_5169 (by omega) hi hQ hd
end KihelFarey
