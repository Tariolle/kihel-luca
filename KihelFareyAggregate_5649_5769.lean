module

public import KihelFareyCases_5649_5659
public import KihelFareyCases_5659_5669
public import KihelFareyCases_5669_5679
public import KihelFareyCases_5679_5689
public import KihelFareyCases_5689_5699
public import KihelFareyCases_5699_5709
public import KihelFareyCases_5709_5719
public import KihelFareyCases_5719_5729
public import KihelFareyCases_5729_5739
public import KihelFareyCases_5739_5749
public import KihelFareyCases_5749_5759
public import KihelFareyCases_5759_5769

public section
namespace KihelFarey
theorem band_5649_5769 {n Q y : Nat} (lo : 5649 ≤ n) (hi : n < 5769) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5659 : n<5659
  · exact band_5649_5659 (by omega) stop5659 hQ hd
  by_cases stop5669 : n<5669
  · exact band_5659_5669 (by omega) stop5669 hQ hd
  by_cases stop5679 : n<5679
  · exact band_5669_5679 (by omega) stop5679 hQ hd
  by_cases stop5689 : n<5689
  · exact band_5679_5689 (by omega) stop5689 hQ hd
  by_cases stop5699 : n<5699
  · exact band_5689_5699 (by omega) stop5699 hQ hd
  by_cases stop5709 : n<5709
  · exact band_5699_5709 (by omega) stop5709 hQ hd
  by_cases stop5719 : n<5719
  · exact band_5709_5719 (by omega) stop5719 hQ hd
  by_cases stop5729 : n<5729
  · exact band_5719_5729 (by omega) stop5729 hQ hd
  by_cases stop5739 : n<5739
  · exact band_5729_5739 (by omega) stop5739 hQ hd
  by_cases stop5749 : n<5749
  · exact band_5739_5749 (by omega) stop5749 hQ hd
  by_cases stop5759 : n<5759
  · exact band_5749_5759 (by omega) stop5759 hQ hd
  exact band_5759_5769 (by omega) hi hQ hd
end KihelFarey
