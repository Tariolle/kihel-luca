module

public import KihelFareyCases_6969_6979
public import KihelFareyCases_6979_6989
public import KihelFareyCases_6989_6999
public import KihelFareyCases_6999_7009
public import KihelFareyCases_7009_7019
public import KihelFareyCases_7019_7029
public import KihelFareyCases_7029_7039
public import KihelFareyCases_7039_7049
public import KihelFareyCases_7049_7059
public import KihelFareyCases_7059_7069
public import KihelFareyCases_7069_7079
public import KihelFareyCases_7079_7089

public section
namespace KihelFarey
theorem band_6969_7089 {n Q y : Nat} (lo : 6969 ≤ n) (hi : n < 7089) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6979 : n<6979
  · exact band_6969_6979 (by omega) stop6979 hQ hd
  by_cases stop6989 : n<6989
  · exact band_6979_6989 (by omega) stop6989 hQ hd
  by_cases stop6999 : n<6999
  · exact band_6989_6999 (by omega) stop6999 hQ hd
  by_cases stop7009 : n<7009
  · exact band_6999_7009 (by omega) stop7009 hQ hd
  by_cases stop7019 : n<7019
  · exact band_7009_7019 (by omega) stop7019 hQ hd
  by_cases stop7029 : n<7029
  · exact band_7019_7029 (by omega) stop7029 hQ hd
  by_cases stop7039 : n<7039
  · exact band_7029_7039 (by omega) stop7039 hQ hd
  by_cases stop7049 : n<7049
  · exact band_7039_7049 (by omega) stop7049 hQ hd
  by_cases stop7059 : n<7059
  · exact band_7049_7059 (by omega) stop7059 hQ hd
  by_cases stop7069 : n<7069
  · exact band_7059_7069 (by omega) stop7069 hQ hd
  by_cases stop7079 : n<7079
  · exact band_7069_7079 (by omega) stop7079 hQ hd
  exact band_7079_7089 (by omega) hi hQ hd
end KihelFarey
