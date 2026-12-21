module

public import KihelFareyCases_6849_6859
public import KihelFareyCases_6859_6869
public import KihelFareyCases_6869_6879
public import KihelFareyCases_6879_6889
public import KihelFareyCases_6889_6899
public import KihelFareyCases_6899_6909
public import KihelFareyCases_6909_6919
public import KihelFareyCases_6919_6929
public import KihelFareyCases_6929_6939
public import KihelFareyCases_6939_6949
public import KihelFareyCases_6949_6959
public import KihelFareyCases_6959_6969

public section
namespace KihelFarey
theorem band_6849_6969 {n Q y : Nat} (lo : 6849 ≤ n) (hi : n < 6969) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6859 : n<6859
  · exact band_6849_6859 (by omega) stop6859 hQ hd
  by_cases stop6869 : n<6869
  · exact band_6859_6869 (by omega) stop6869 hQ hd
  by_cases stop6879 : n<6879
  · exact band_6869_6879 (by omega) stop6879 hQ hd
  by_cases stop6889 : n<6889
  · exact band_6879_6889 (by omega) stop6889 hQ hd
  by_cases stop6899 : n<6899
  · exact band_6889_6899 (by omega) stop6899 hQ hd
  by_cases stop6909 : n<6909
  · exact band_6899_6909 (by omega) stop6909 hQ hd
  by_cases stop6919 : n<6919
  · exact band_6909_6919 (by omega) stop6919 hQ hd
  by_cases stop6929 : n<6929
  · exact band_6919_6929 (by omega) stop6929 hQ hd
  by_cases stop6939 : n<6939
  · exact band_6929_6939 (by omega) stop6939 hQ hd
  by_cases stop6949 : n<6949
  · exact band_6939_6949 (by omega) stop6949 hQ hd
  by_cases stop6959 : n<6959
  · exact band_6949_6959 (by omega) stop6959 hQ hd
  exact band_6959_6969 (by omega) hi hQ hd
end KihelFarey
