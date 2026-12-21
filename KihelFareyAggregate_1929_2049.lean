module

public import KihelFareyCases_1929_1939
public import KihelFareyCases_1939_1949
public import KihelFareyCases_1949_1959
public import KihelFareyCases_1959_1969
public import KihelFareyCases_1969_1979
public import KihelFareyCases_1979_1989
public import KihelFareyCases_1989_1999
public import KihelFareyCases_1999_2009
public import KihelFareyCases_2009_2019
public import KihelFareyCases_2019_2029
public import KihelFareyCases_2029_2039
public import KihelFareyCases_2039_2049

public section
namespace KihelFarey
theorem band_1929_2049 {n Q y : Nat} (lo : 1929 ≤ n) (hi : n < 2049) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1939 : n<1939
  · exact band_1929_1939 (by omega) stop1939 hQ hd
  by_cases stop1949 : n<1949
  · exact band_1939_1949 (by omega) stop1949 hQ hd
  by_cases stop1959 : n<1959
  · exact band_1949_1959 (by omega) stop1959 hQ hd
  by_cases stop1969 : n<1969
  · exact band_1959_1969 (by omega) stop1969 hQ hd
  by_cases stop1979 : n<1979
  · exact band_1969_1979 (by omega) stop1979 hQ hd
  by_cases stop1989 : n<1989
  · exact band_1979_1989 (by omega) stop1989 hQ hd
  by_cases stop1999 : n<1999
  · exact band_1989_1999 (by omega) stop1999 hQ hd
  by_cases stop2009 : n<2009
  · exact band_1999_2009 (by omega) stop2009 hQ hd
  by_cases stop2019 : n<2019
  · exact band_2009_2019 (by omega) stop2019 hQ hd
  by_cases stop2029 : n<2029
  · exact band_2019_2029 (by omega) stop2029 hQ hd
  by_cases stop2039 : n<2039
  · exact band_2029_2039 (by omega) stop2039 hQ hd
  exact band_2039_2049 (by omega) hi hQ hd
end KihelFarey
