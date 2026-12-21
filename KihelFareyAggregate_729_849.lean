module

public import KihelFareyCases_729_739
public import KihelFareyCases_739_749
public import KihelFareyCases_749_759
public import KihelFareyCases_759_769
public import KihelFareyCases_769_779
public import KihelFareyCases_779_789
public import KihelFareyCases_789_799
public import KihelFareyCases_799_809
public import KihelFareyCases_809_819
public import KihelFareyCases_819_829
public import KihelFareyCases_829_839
public import KihelFareyCases_839_849

public section
namespace KihelFarey
theorem band_729_849 {n Q y : Nat} (lo : 729 ≤ n) (hi : n < 849) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop739 : n<739
  · exact band_729_739 (by omega) stop739 hQ hd
  by_cases stop749 : n<749
  · exact band_739_749 (by omega) stop749 hQ hd
  by_cases stop759 : n<759
  · exact band_749_759 (by omega) stop759 hQ hd
  by_cases stop769 : n<769
  · exact band_759_769 (by omega) stop769 hQ hd
  by_cases stop779 : n<779
  · exact band_769_779 (by omega) stop779 hQ hd
  by_cases stop789 : n<789
  · exact band_779_789 (by omega) stop789 hQ hd
  by_cases stop799 : n<799
  · exact band_789_799 (by omega) stop799 hQ hd
  by_cases stop809 : n<809
  · exact band_799_809 (by omega) stop809 hQ hd
  by_cases stop819 : n<819
  · exact band_809_819 (by omega) stop819 hQ hd
  by_cases stop829 : n<829
  · exact band_819_829 (by omega) stop829 hQ hd
  by_cases stop839 : n<839
  · exact band_829_839 (by omega) stop839 hQ hd
  exact band_839_849 (by omega) hi hQ hd
end KihelFarey
