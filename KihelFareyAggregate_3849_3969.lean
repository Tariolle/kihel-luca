module

public import KihelFareyCases_3849_3859
public import KihelFareyCases_3859_3869
public import KihelFareyCases_3869_3879
public import KihelFareyCases_3879_3889
public import KihelFareyCases_3889_3899
public import KihelFareyCases_3899_3909
public import KihelFareyCases_3909_3919
public import KihelFareyCases_3919_3929
public import KihelFareyCases_3929_3939
public import KihelFareyCases_3939_3949
public import KihelFareyCases_3949_3959
public import KihelFareyCases_3959_3969

public section
namespace KihelFarey
theorem band_3849_3969 {n Q y : Nat} (lo : 3849 ≤ n) (hi : n < 3969) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3859 : n<3859
  · exact band_3849_3859 (by omega) stop3859 hQ hd
  by_cases stop3869 : n<3869
  · exact band_3859_3869 (by omega) stop3869 hQ hd
  by_cases stop3879 : n<3879
  · exact band_3869_3879 (by omega) stop3879 hQ hd
  by_cases stop3889 : n<3889
  · exact band_3879_3889 (by omega) stop3889 hQ hd
  by_cases stop3899 : n<3899
  · exact band_3889_3899 (by omega) stop3899 hQ hd
  by_cases stop3909 : n<3909
  · exact band_3899_3909 (by omega) stop3909 hQ hd
  by_cases stop3919 : n<3919
  · exact band_3909_3919 (by omega) stop3919 hQ hd
  by_cases stop3929 : n<3929
  · exact band_3919_3929 (by omega) stop3929 hQ hd
  by_cases stop3939 : n<3939
  · exact band_3929_3939 (by omega) stop3939 hQ hd
  by_cases stop3949 : n<3949
  · exact band_3939_3949 (by omega) stop3949 hQ hd
  by_cases stop3959 : n<3959
  · exact band_3949_3959 (by omega) stop3959 hQ hd
  exact band_3959_3969 (by omega) hi hQ hd
end KihelFarey
