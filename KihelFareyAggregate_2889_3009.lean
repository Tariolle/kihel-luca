module

public import KihelFareyCases_2889_2899
public import KihelFareyCases_2899_2909
public import KihelFareyCases_2909_2919
public import KihelFareyCases_2919_2929
public import KihelFareyCases_2929_2939
public import KihelFareyCases_2939_2949
public import KihelFareyCases_2949_2959
public import KihelFareyCases_2959_2969
public import KihelFareyCases_2969_2979
public import KihelFareyCases_2979_2989
public import KihelFareyCases_2989_2999
public import KihelFareyCases_2999_3009

public section
namespace KihelFarey
theorem band_2889_3009 {n Q y : Nat} (lo : 2889 ≤ n) (hi : n < 3009) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop2899 : n<2899
  · exact band_2889_2899 (by omega) stop2899 hQ hd
  by_cases stop2909 : n<2909
  · exact band_2899_2909 (by omega) stop2909 hQ hd
  by_cases stop2919 : n<2919
  · exact band_2909_2919 (by omega) stop2919 hQ hd
  by_cases stop2929 : n<2929
  · exact band_2919_2929 (by omega) stop2929 hQ hd
  by_cases stop2939 : n<2939
  · exact band_2929_2939 (by omega) stop2939 hQ hd
  by_cases stop2949 : n<2949
  · exact band_2939_2949 (by omega) stop2949 hQ hd
  by_cases stop2959 : n<2959
  · exact band_2949_2959 (by omega) stop2959 hQ hd
  by_cases stop2969 : n<2969
  · exact band_2959_2969 (by omega) stop2969 hQ hd
  by_cases stop2979 : n<2979
  · exact band_2969_2979 (by omega) stop2979 hQ hd
  by_cases stop2989 : n<2989
  · exact band_2979_2989 (by omega) stop2989 hQ hd
  by_cases stop2999 : n<2999
  · exact band_2989_2999 (by omega) stop2999 hQ hd
  exact band_2999_3009 (by omega) hi hQ hd
end KihelFarey
