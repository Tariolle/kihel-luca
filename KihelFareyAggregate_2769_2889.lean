module

public import KihelFareyCases_2769_2779
public import KihelFareyCases_2779_2789
public import KihelFareyCases_2789_2799
public import KihelFareyCases_2799_2809
public import KihelFareyCases_2809_2819
public import KihelFareyCases_2819_2829
public import KihelFareyCases_2829_2839
public import KihelFareyCases_2839_2849
public import KihelFareyCases_2849_2859
public import KihelFareyCases_2859_2869
public import KihelFareyCases_2869_2879
public import KihelFareyCases_2879_2889

public section
namespace KihelFarey
theorem band_2769_2889 {n Q y : Nat} (lo : 2769 ≤ n) (hi : n < 2889) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop2779 : n<2779
  · exact band_2769_2779 (by omega) stop2779 hQ hd
  by_cases stop2789 : n<2789
  · exact band_2779_2789 (by omega) stop2789 hQ hd
  by_cases stop2799 : n<2799
  · exact band_2789_2799 (by omega) stop2799 hQ hd
  by_cases stop2809 : n<2809
  · exact band_2799_2809 (by omega) stop2809 hQ hd
  by_cases stop2819 : n<2819
  · exact band_2809_2819 (by omega) stop2819 hQ hd
  by_cases stop2829 : n<2829
  · exact band_2819_2829 (by omega) stop2829 hQ hd
  by_cases stop2839 : n<2839
  · exact band_2829_2839 (by omega) stop2839 hQ hd
  by_cases stop2849 : n<2849
  · exact band_2839_2849 (by omega) stop2849 hQ hd
  by_cases stop2859 : n<2859
  · exact band_2849_2859 (by omega) stop2859 hQ hd
  by_cases stop2869 : n<2869
  · exact band_2859_2869 (by omega) stop2869 hQ hd
  by_cases stop2879 : n<2879
  · exact band_2869_2879 (by omega) stop2879 hQ hd
  exact band_2879_2889 (by omega) hi hQ hd
end KihelFarey
