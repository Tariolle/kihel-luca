module

public import KihelFareyCases_4929_4939
public import KihelFareyCases_4939_4949
public import KihelFareyCases_4949_4959
public import KihelFareyCases_4959_4969
public import KihelFareyCases_4969_4979
public import KihelFareyCases_4979_4989
public import KihelFareyCases_4989_4999
public import KihelFareyCases_4999_5009
public import KihelFareyCases_5009_5019
public import KihelFareyCases_5019_5029
public import KihelFareyCases_5029_5039
public import KihelFareyCases_5039_5049

public section
namespace KihelFarey
theorem band_4929_5049 {n Q y : Nat} (lo : 4929 ≤ n) (hi : n < 5049) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4939 : n<4939
  · exact band_4929_4939 (by omega) stop4939 hQ hd
  by_cases stop4949 : n<4949
  · exact band_4939_4949 (by omega) stop4949 hQ hd
  by_cases stop4959 : n<4959
  · exact band_4949_4959 (by omega) stop4959 hQ hd
  by_cases stop4969 : n<4969
  · exact band_4959_4969 (by omega) stop4969 hQ hd
  by_cases stop4979 : n<4979
  · exact band_4969_4979 (by omega) stop4979 hQ hd
  by_cases stop4989 : n<4989
  · exact band_4979_4989 (by omega) stop4989 hQ hd
  by_cases stop4999 : n<4999
  · exact band_4989_4999 (by omega) stop4999 hQ hd
  by_cases stop5009 : n<5009
  · exact band_4999_5009 (by omega) stop5009 hQ hd
  by_cases stop5019 : n<5019
  · exact band_5009_5019 (by omega) stop5019 hQ hd
  by_cases stop5029 : n<5029
  · exact band_5019_5029 (by omega) stop5029 hQ hd
  by_cases stop5039 : n<5039
  · exact band_5029_5039 (by omega) stop5039 hQ hd
  exact band_5039_5049 (by omega) hi hQ hd
end KihelFarey
