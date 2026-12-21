module

public import KihelFareyCases_5769_5779
public import KihelFareyCases_5779_5789
public import KihelFareyCases_5789_5799
public import KihelFareyCases_5799_5809
public import KihelFareyCases_5809_5819
public import KihelFareyCases_5819_5829
public import KihelFareyCases_5829_5839
public import KihelFareyCases_5839_5849
public import KihelFareyCases_5849_5859
public import KihelFareyCases_5859_5869
public import KihelFareyCases_5869_5879
public import KihelFareyCases_5879_5889

public section
namespace KihelFarey
theorem band_5769_5889 {n Q y : Nat} (lo : 5769 ≤ n) (hi : n < 5889) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5779 : n<5779
  · exact band_5769_5779 (by omega) stop5779 hQ hd
  by_cases stop5789 : n<5789
  · exact band_5779_5789 (by omega) stop5789 hQ hd
  by_cases stop5799 : n<5799
  · exact band_5789_5799 (by omega) stop5799 hQ hd
  by_cases stop5809 : n<5809
  · exact band_5799_5809 (by omega) stop5809 hQ hd
  by_cases stop5819 : n<5819
  · exact band_5809_5819 (by omega) stop5819 hQ hd
  by_cases stop5829 : n<5829
  · exact band_5819_5829 (by omega) stop5829 hQ hd
  by_cases stop5839 : n<5839
  · exact band_5829_5839 (by omega) stop5839 hQ hd
  by_cases stop5849 : n<5849
  · exact band_5839_5849 (by omega) stop5849 hQ hd
  by_cases stop5859 : n<5859
  · exact band_5849_5859 (by omega) stop5859 hQ hd
  by_cases stop5869 : n<5869
  · exact band_5859_5869 (by omega) stop5869 hQ hd
  by_cases stop5879 : n<5879
  · exact band_5869_5879 (by omega) stop5879 hQ hd
  exact band_5879_5889 (by omega) hi hQ hd
end KihelFarey
