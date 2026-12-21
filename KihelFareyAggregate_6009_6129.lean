module

public import KihelFareyCases_6009_6019
public import KihelFareyCases_6019_6029
public import KihelFareyCases_6029_6039
public import KihelFareyCases_6039_6049
public import KihelFareyCases_6049_6059
public import KihelFareyCases_6059_6069
public import KihelFareyCases_6069_6079
public import KihelFareyCases_6079_6089
public import KihelFareyCases_6089_6099
public import KihelFareyCases_6099_6109
public import KihelFareyCases_6109_6119
public import KihelFareyCases_6119_6129

public section
namespace KihelFarey
theorem band_6009_6129 {n Q y : Nat} (lo : 6009 ≤ n) (hi : n < 6129) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6019 : n<6019
  · exact band_6009_6019 (by omega) stop6019 hQ hd
  by_cases stop6029 : n<6029
  · exact band_6019_6029 (by omega) stop6029 hQ hd
  by_cases stop6039 : n<6039
  · exact band_6029_6039 (by omega) stop6039 hQ hd
  by_cases stop6049 : n<6049
  · exact band_6039_6049 (by omega) stop6049 hQ hd
  by_cases stop6059 : n<6059
  · exact band_6049_6059 (by omega) stop6059 hQ hd
  by_cases stop6069 : n<6069
  · exact band_6059_6069 (by omega) stop6069 hQ hd
  by_cases stop6079 : n<6079
  · exact band_6069_6079 (by omega) stop6079 hQ hd
  by_cases stop6089 : n<6089
  · exact band_6079_6089 (by omega) stop6089 hQ hd
  by_cases stop6099 : n<6099
  · exact band_6089_6099 (by omega) stop6099 hQ hd
  by_cases stop6109 : n<6109
  · exact band_6099_6109 (by omega) stop6109 hQ hd
  by_cases stop6119 : n<6119
  · exact band_6109_6119 (by omega) stop6119 hQ hd
  exact band_6119_6129 (by omega) hi hQ hd
end KihelFarey
