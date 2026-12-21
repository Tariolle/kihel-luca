module

public import KihelFareyCases_7809_7819
public import KihelFareyCases_7819_7829
public import KihelFareyCases_7829_7839
public import KihelFareyCases_7839_7849
public import KihelFareyCases_7849_7859
public import KihelFareyCases_7859_7869
public import KihelFareyCases_7869_7879
public import KihelFareyCases_7879_7889
public import KihelFareyCases_7889_7899
public import KihelFareyCases_7899_7909
public import KihelFareyCases_7909_7919
public import KihelFareyCases_7919_7929

public section
namespace KihelFarey
theorem band_7809_7929 {n Q y : Nat} (lo : 7809 ≤ n) (hi : n < 7929) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7819 : n<7819
  · exact band_7809_7819 (by omega) stop7819 hQ hd
  by_cases stop7829 : n<7829
  · exact band_7819_7829 (by omega) stop7829 hQ hd
  by_cases stop7839 : n<7839
  · exact band_7829_7839 (by omega) stop7839 hQ hd
  by_cases stop7849 : n<7849
  · exact band_7839_7849 (by omega) stop7849 hQ hd
  by_cases stop7859 : n<7859
  · exact band_7849_7859 (by omega) stop7859 hQ hd
  by_cases stop7869 : n<7869
  · exact band_7859_7869 (by omega) stop7869 hQ hd
  by_cases stop7879 : n<7879
  · exact band_7869_7879 (by omega) stop7879 hQ hd
  by_cases stop7889 : n<7889
  · exact band_7879_7889 (by omega) stop7889 hQ hd
  by_cases stop7899 : n<7899
  · exact band_7889_7899 (by omega) stop7899 hQ hd
  by_cases stop7909 : n<7909
  · exact band_7899_7909 (by omega) stop7909 hQ hd
  by_cases stop7919 : n<7919
  · exact band_7909_7919 (by omega) stop7919 hQ hd
  exact band_7919_7929 (by omega) hi hQ hd
end KihelFarey
