module

public import KihelFareyCases_4689_4699
public import KihelFareyCases_4699_4709
public import KihelFareyCases_4709_4719
public import KihelFareyCases_4719_4729
public import KihelFareyCases_4729_4739
public import KihelFareyCases_4739_4749
public import KihelFareyCases_4749_4759
public import KihelFareyCases_4759_4769
public import KihelFareyCases_4769_4779
public import KihelFareyCases_4779_4789
public import KihelFareyCases_4789_4799
public import KihelFareyCases_4799_4809

public section
namespace KihelFarey
theorem band_4689_4809 {n Q y : Nat} (lo : 4689 ≤ n) (hi : n < 4809) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4699 : n<4699
  · exact band_4689_4699 (by omega) stop4699 hQ hd
  by_cases stop4709 : n<4709
  · exact band_4699_4709 (by omega) stop4709 hQ hd
  by_cases stop4719 : n<4719
  · exact band_4709_4719 (by omega) stop4719 hQ hd
  by_cases stop4729 : n<4729
  · exact band_4719_4729 (by omega) stop4729 hQ hd
  by_cases stop4739 : n<4739
  · exact band_4729_4739 (by omega) stop4739 hQ hd
  by_cases stop4749 : n<4749
  · exact band_4739_4749 (by omega) stop4749 hQ hd
  by_cases stop4759 : n<4759
  · exact band_4749_4759 (by omega) stop4759 hQ hd
  by_cases stop4769 : n<4769
  · exact band_4759_4769 (by omega) stop4769 hQ hd
  by_cases stop4779 : n<4779
  · exact band_4769_4779 (by omega) stop4779 hQ hd
  by_cases stop4789 : n<4789
  · exact band_4779_4789 (by omega) stop4789 hQ hd
  by_cases stop4799 : n<4799
  · exact band_4789_4799 (by omega) stop4799 hQ hd
  exact band_4799_4809 (by omega) hi hQ hd
end KihelFarey
