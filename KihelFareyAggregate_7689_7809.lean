module

public import KihelFareyCases_7689_7699
public import KihelFareyCases_7699_7709
public import KihelFareyCases_7709_7719
public import KihelFareyCases_7719_7729
public import KihelFareyCases_7729_7739
public import KihelFareyCases_7739_7749
public import KihelFareyCases_7749_7759
public import KihelFareyCases_7759_7769
public import KihelFareyCases_7769_7779
public import KihelFareyCases_7779_7789
public import KihelFareyCases_7789_7799
public import KihelFareyCases_7799_7809

public section
namespace KihelFarey
theorem band_7689_7809 {n Q y : Nat} (lo : 7689 ≤ n) (hi : n < 7809) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7699 : n<7699
  · exact band_7689_7699 (by omega) stop7699 hQ hd
  by_cases stop7709 : n<7709
  · exact band_7699_7709 (by omega) stop7709 hQ hd
  by_cases stop7719 : n<7719
  · exact band_7709_7719 (by omega) stop7719 hQ hd
  by_cases stop7729 : n<7729
  · exact band_7719_7729 (by omega) stop7729 hQ hd
  by_cases stop7739 : n<7739
  · exact band_7729_7739 (by omega) stop7739 hQ hd
  by_cases stop7749 : n<7749
  · exact band_7739_7749 (by omega) stop7749 hQ hd
  by_cases stop7759 : n<7759
  · exact band_7749_7759 (by omega) stop7759 hQ hd
  by_cases stop7769 : n<7769
  · exact band_7759_7769 (by omega) stop7769 hQ hd
  by_cases stop7779 : n<7779
  · exact band_7769_7779 (by omega) stop7779 hQ hd
  by_cases stop7789 : n<7789
  · exact band_7779_7789 (by omega) stop7789 hQ hd
  by_cases stop7799 : n<7799
  · exact band_7789_7799 (by omega) stop7799 hQ hd
  exact band_7799_7809 (by omega) hi hQ hd
end KihelFarey
