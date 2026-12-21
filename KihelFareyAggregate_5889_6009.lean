module

public import KihelFareyCases_5889_5899
public import KihelFareyCases_5899_5909
public import KihelFareyCases_5909_5919
public import KihelFareyCases_5919_5929
public import KihelFareyCases_5929_5939
public import KihelFareyCases_5939_5949
public import KihelFareyCases_5949_5959
public import KihelFareyCases_5959_5969
public import KihelFareyCases_5969_5979
public import KihelFareyCases_5979_5989
public import KihelFareyCases_5989_5999
public import KihelFareyCases_5999_6009

public section
namespace KihelFarey
theorem band_5889_6009 {n Q y : Nat} (lo : 5889 ≤ n) (hi : n < 6009) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5899 : n<5899
  · exact band_5889_5899 (by omega) stop5899 hQ hd
  by_cases stop5909 : n<5909
  · exact band_5899_5909 (by omega) stop5909 hQ hd
  by_cases stop5919 : n<5919
  · exact band_5909_5919 (by omega) stop5919 hQ hd
  by_cases stop5929 : n<5929
  · exact band_5919_5929 (by omega) stop5929 hQ hd
  by_cases stop5939 : n<5939
  · exact band_5929_5939 (by omega) stop5939 hQ hd
  by_cases stop5949 : n<5949
  · exact band_5939_5949 (by omega) stop5949 hQ hd
  by_cases stop5959 : n<5959
  · exact band_5949_5959 (by omega) stop5959 hQ hd
  by_cases stop5969 : n<5969
  · exact band_5959_5969 (by omega) stop5969 hQ hd
  by_cases stop5979 : n<5979
  · exact band_5969_5979 (by omega) stop5979 hQ hd
  by_cases stop5989 : n<5989
  · exact band_5979_5989 (by omega) stop5989 hQ hd
  by_cases stop5999 : n<5999
  · exact band_5989_5999 (by omega) stop5999 hQ hd
  exact band_5999_6009 (by omega) hi hQ hd
end KihelFarey
