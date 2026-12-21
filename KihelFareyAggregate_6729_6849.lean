module

public import KihelFareyCases_6729_6739
public import KihelFareyCases_6739_6749
public import KihelFareyCases_6749_6759
public import KihelFareyCases_6759_6769
public import KihelFareyCases_6769_6779
public import KihelFareyCases_6779_6789
public import KihelFareyCases_6789_6799
public import KihelFareyCases_6799_6809
public import KihelFareyCases_6809_6819
public import KihelFareyCases_6819_6829
public import KihelFareyCases_6829_6839
public import KihelFareyCases_6839_6849

public section
namespace KihelFarey
theorem band_6729_6849 {n Q y : Nat} (lo : 6729 ≤ n) (hi : n < 6849) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6739 : n<6739
  · exact band_6729_6739 (by omega) stop6739 hQ hd
  by_cases stop6749 : n<6749
  · exact band_6739_6749 (by omega) stop6749 hQ hd
  by_cases stop6759 : n<6759
  · exact band_6749_6759 (by omega) stop6759 hQ hd
  by_cases stop6769 : n<6769
  · exact band_6759_6769 (by omega) stop6769 hQ hd
  by_cases stop6779 : n<6779
  · exact band_6769_6779 (by omega) stop6779 hQ hd
  by_cases stop6789 : n<6789
  · exact band_6779_6789 (by omega) stop6789 hQ hd
  by_cases stop6799 : n<6799
  · exact band_6789_6799 (by omega) stop6799 hQ hd
  by_cases stop6809 : n<6809
  · exact band_6799_6809 (by omega) stop6809 hQ hd
  by_cases stop6819 : n<6819
  · exact band_6809_6819 (by omega) stop6819 hQ hd
  by_cases stop6829 : n<6829
  · exact band_6819_6829 (by omega) stop6829 hQ hd
  by_cases stop6839 : n<6839
  · exact band_6829_6839 (by omega) stop6839 hQ hd
  exact band_6839_6849 (by omega) hi hQ hd
end KihelFarey
