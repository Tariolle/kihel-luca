module

public import KihelFareyCases_3009_3019
public import KihelFareyCases_3019_3029
public import KihelFareyCases_3029_3039
public import KihelFareyCases_3039_3049
public import KihelFareyCases_3049_3059
public import KihelFareyCases_3059_3069
public import KihelFareyCases_3069_3079
public import KihelFareyCases_3079_3089
public import KihelFareyCases_3089_3099
public import KihelFareyCases_3099_3109
public import KihelFareyCases_3109_3119
public import KihelFareyCases_3119_3129

public section
namespace KihelFarey
theorem band_3009_3129 {n Q y : Nat} (lo : 3009 ≤ n) (hi : n < 3129) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3019 : n<3019
  · exact band_3009_3019 (by omega) stop3019 hQ hd
  by_cases stop3029 : n<3029
  · exact band_3019_3029 (by omega) stop3029 hQ hd
  by_cases stop3039 : n<3039
  · exact band_3029_3039 (by omega) stop3039 hQ hd
  by_cases stop3049 : n<3049
  · exact band_3039_3049 (by omega) stop3049 hQ hd
  by_cases stop3059 : n<3059
  · exact band_3049_3059 (by omega) stop3059 hQ hd
  by_cases stop3069 : n<3069
  · exact band_3059_3069 (by omega) stop3069 hQ hd
  by_cases stop3079 : n<3079
  · exact band_3069_3079 (by omega) stop3079 hQ hd
  by_cases stop3089 : n<3089
  · exact band_3079_3089 (by omega) stop3089 hQ hd
  by_cases stop3099 : n<3099
  · exact band_3089_3099 (by omega) stop3099 hQ hd
  by_cases stop3109 : n<3109
  · exact band_3099_3109 (by omega) stop3109 hQ hd
  by_cases stop3119 : n<3119
  · exact band_3109_3119 (by omega) stop3119 hQ hd
  exact band_3119_3129 (by omega) hi hQ hd
end KihelFarey
