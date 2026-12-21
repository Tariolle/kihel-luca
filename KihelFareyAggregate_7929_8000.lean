module

public import KihelFareyCases_7929_7939
public import KihelFareyCases_7939_7949
public import KihelFareyCases_7949_7959
public import KihelFareyCases_7959_7969
public import KihelFareyCases_7969_7979
public import KihelFareyCases_7979_7989
public import KihelFareyCases_7989_7999
public import KihelFareyCases_7999_8000

public section
namespace KihelFarey
theorem band_7929_8000 {n Q y : Nat} (lo : 7929 ≤ n) (hi : n < 8000) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7939 : n<7939
  · exact band_7929_7939 (by omega) stop7939 hQ hd
  by_cases stop7949 : n<7949
  · exact band_7939_7949 (by omega) stop7949 hQ hd
  by_cases stop7959 : n<7959
  · exact band_7949_7959 (by omega) stop7959 hQ hd
  by_cases stop7969 : n<7969
  · exact band_7959_7969 (by omega) stop7969 hQ hd
  by_cases stop7979 : n<7979
  · exact band_7969_7979 (by omega) stop7979 hQ hd
  by_cases stop7989 : n<7989
  · exact band_7979_7989 (by omega) stop7989 hQ hd
  by_cases stop7999 : n<7999
  · exact band_7989_7999 (by omega) stop7999 hQ hd
  exact band_7999_8000 (by omega) hi hQ hd
end KihelFarey
