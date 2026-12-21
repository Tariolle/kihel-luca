module

public import KihelFareyCases_969_979
public import KihelFareyCases_979_989
public import KihelFareyCases_989_999
public import KihelFareyCases_999_1009
public import KihelFareyCases_1009_1019
public import KihelFareyCases_1019_1029
public import KihelFareyCases_1029_1039
public import KihelFareyCases_1039_1049
public import KihelFareyCases_1049_1059
public import KihelFareyCases_1059_1069
public import KihelFareyCases_1069_1079
public import KihelFareyCases_1079_1089

public section
namespace KihelFarey
theorem band_969_1089 {n Q y : Nat} (lo : 969 ≤ n) (hi : n < 1089) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop979 : n<979
  · exact band_969_979 (by omega) stop979 hQ hd
  by_cases stop989 : n<989
  · exact band_979_989 (by omega) stop989 hQ hd
  by_cases stop999 : n<999
  · exact band_989_999 (by omega) stop999 hQ hd
  by_cases stop1009 : n<1009
  · exact band_999_1009 (by omega) stop1009 hQ hd
  by_cases stop1019 : n<1019
  · exact band_1009_1019 (by omega) stop1019 hQ hd
  by_cases stop1029 : n<1029
  · exact band_1019_1029 (by omega) stop1029 hQ hd
  by_cases stop1039 : n<1039
  · exact band_1029_1039 (by omega) stop1039 hQ hd
  by_cases stop1049 : n<1049
  · exact band_1039_1049 (by omega) stop1049 hQ hd
  by_cases stop1059 : n<1059
  · exact band_1049_1059 (by omega) stop1059 hQ hd
  by_cases stop1069 : n<1069
  · exact band_1059_1069 (by omega) stop1069 hQ hd
  by_cases stop1079 : n<1079
  · exact band_1069_1079 (by omega) stop1079 hQ hd
  exact band_1079_1089 (by omega) hi hQ hd
end KihelFarey
