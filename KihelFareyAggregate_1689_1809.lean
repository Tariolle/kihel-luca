module

public import KihelFareyCases_1689_1699
public import KihelFareyCases_1699_1709
public import KihelFareyCases_1709_1719
public import KihelFareyCases_1719_1729
public import KihelFareyCases_1729_1739
public import KihelFareyCases_1739_1749
public import KihelFareyCases_1749_1759
public import KihelFareyCases_1759_1769
public import KihelFareyCases_1769_1779
public import KihelFareyCases_1779_1789
public import KihelFareyCases_1789_1799
public import KihelFareyCases_1799_1809

public section
namespace KihelFarey
theorem band_1689_1809 {n Q y : Nat} (lo : 1689 ≤ n) (hi : n < 1809) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1699 : n<1699
  · exact band_1689_1699 (by omega) stop1699 hQ hd
  by_cases stop1709 : n<1709
  · exact band_1699_1709 (by omega) stop1709 hQ hd
  by_cases stop1719 : n<1719
  · exact band_1709_1719 (by omega) stop1719 hQ hd
  by_cases stop1729 : n<1729
  · exact band_1719_1729 (by omega) stop1729 hQ hd
  by_cases stop1739 : n<1739
  · exact band_1729_1739 (by omega) stop1739 hQ hd
  by_cases stop1749 : n<1749
  · exact band_1739_1749 (by omega) stop1749 hQ hd
  by_cases stop1759 : n<1759
  · exact band_1749_1759 (by omega) stop1759 hQ hd
  by_cases stop1769 : n<1769
  · exact band_1759_1769 (by omega) stop1769 hQ hd
  by_cases stop1779 : n<1779
  · exact band_1769_1779 (by omega) stop1779 hQ hd
  by_cases stop1789 : n<1789
  · exact band_1779_1789 (by omega) stop1789 hQ hd
  by_cases stop1799 : n<1799
  · exact band_1789_1799 (by omega) stop1799 hQ hd
  exact band_1799_1809 (by omega) hi hQ hd
end KihelFarey
