module

public import KihelFareyCases_3729_3739
public import KihelFareyCases_3739_3749
public import KihelFareyCases_3749_3759
public import KihelFareyCases_3759_3769
public import KihelFareyCases_3769_3779
public import KihelFareyCases_3779_3789
public import KihelFareyCases_3789_3799
public import KihelFareyCases_3799_3809
public import KihelFareyCases_3809_3819
public import KihelFareyCases_3819_3829
public import KihelFareyCases_3829_3839
public import KihelFareyCases_3839_3849

public section
namespace KihelFarey
theorem band_3729_3849 {n Q y : Nat} (lo : 3729 ≤ n) (hi : n < 3849) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3739 : n<3739
  · exact band_3729_3739 (by omega) stop3739 hQ hd
  by_cases stop3749 : n<3749
  · exact band_3739_3749 (by omega) stop3749 hQ hd
  by_cases stop3759 : n<3759
  · exact band_3749_3759 (by omega) stop3759 hQ hd
  by_cases stop3769 : n<3769
  · exact band_3759_3769 (by omega) stop3769 hQ hd
  by_cases stop3779 : n<3779
  · exact band_3769_3779 (by omega) stop3779 hQ hd
  by_cases stop3789 : n<3789
  · exact band_3779_3789 (by omega) stop3789 hQ hd
  by_cases stop3799 : n<3799
  · exact band_3789_3799 (by omega) stop3799 hQ hd
  by_cases stop3809 : n<3809
  · exact band_3799_3809 (by omega) stop3809 hQ hd
  by_cases stop3819 : n<3819
  · exact band_3809_3819 (by omega) stop3819 hQ hd
  by_cases stop3829 : n<3829
  · exact band_3819_3829 (by omega) stop3829 hQ hd
  by_cases stop3839 : n<3839
  · exact band_3829_3839 (by omega) stop3839 hQ hd
  exact band_3839_3849 (by omega) hi hQ hd
end KihelFarey
