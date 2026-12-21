module

public import KihelFareyCases_849_859
public import KihelFareyCases_859_869
public import KihelFareyCases_869_879
public import KihelFareyCases_879_889
public import KihelFareyCases_889_899
public import KihelFareyCases_899_909
public import KihelFareyCases_909_919
public import KihelFareyCases_919_929
public import KihelFareyCases_929_939
public import KihelFareyCases_939_949
public import KihelFareyCases_949_959
public import KihelFareyCases_959_969

public section
namespace KihelFarey
theorem band_849_969 {n Q y : Nat} (lo : 849 ≤ n) (hi : n < 969) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop859 : n<859
  · exact band_849_859 (by omega) stop859 hQ hd
  by_cases stop869 : n<869
  · exact band_859_869 (by omega) stop869 hQ hd
  by_cases stop879 : n<879
  · exact band_869_879 (by omega) stop879 hQ hd
  by_cases stop889 : n<889
  · exact band_879_889 (by omega) stop889 hQ hd
  by_cases stop899 : n<899
  · exact band_889_899 (by omega) stop899 hQ hd
  by_cases stop909 : n<909
  · exact band_899_909 (by omega) stop909 hQ hd
  by_cases stop919 : n<919
  · exact band_909_919 (by omega) stop919 hQ hd
  by_cases stop929 : n<929
  · exact band_919_929 (by omega) stop929 hQ hd
  by_cases stop939 : n<939
  · exact band_929_939 (by omega) stop939 hQ hd
  by_cases stop949 : n<949
  · exact band_939_949 (by omega) stop949 hQ hd
  by_cases stop959 : n<959
  · exact band_949_959 (by omega) stop959 hQ hd
  exact band_959_969 (by omega) hi hQ hd
end KihelFarey
