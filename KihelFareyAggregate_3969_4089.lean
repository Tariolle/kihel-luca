module

public import KihelFareyCases_3969_3979
public import KihelFareyCases_3979_3989
public import KihelFareyCases_3989_3999
public import KihelFareyCases_3999_4009
public import KihelFareyCases_4009_4019
public import KihelFareyCases_4019_4029
public import KihelFareyCases_4029_4039
public import KihelFareyCases_4039_4049
public import KihelFareyCases_4049_4059
public import KihelFareyCases_4059_4069
public import KihelFareyCases_4069_4079
public import KihelFareyCases_4079_4089

public section
namespace KihelFarey
theorem band_3969_4089 {n Q y : Nat} (lo : 3969 ≤ n) (hi : n < 4089) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3979 : n<3979
  · exact band_3969_3979 (by omega) stop3979 hQ hd
  by_cases stop3989 : n<3989
  · exact band_3979_3989 (by omega) stop3989 hQ hd
  by_cases stop3999 : n<3999
  · exact band_3989_3999 (by omega) stop3999 hQ hd
  by_cases stop4009 : n<4009
  · exact band_3999_4009 (by omega) stop4009 hQ hd
  by_cases stop4019 : n<4019
  · exact band_4009_4019 (by omega) stop4019 hQ hd
  by_cases stop4029 : n<4029
  · exact band_4019_4029 (by omega) stop4029 hQ hd
  by_cases stop4039 : n<4039
  · exact band_4029_4039 (by omega) stop4039 hQ hd
  by_cases stop4049 : n<4049
  · exact band_4039_4049 (by omega) stop4049 hQ hd
  by_cases stop4059 : n<4059
  · exact band_4049_4059 (by omega) stop4059 hQ hd
  by_cases stop4069 : n<4069
  · exact band_4059_4069 (by omega) stop4069 hQ hd
  by_cases stop4079 : n<4079
  · exact band_4069_4079 (by omega) stop4079 hQ hd
  exact band_4079_4089 (by omega) hi hQ hd
end KihelFarey
