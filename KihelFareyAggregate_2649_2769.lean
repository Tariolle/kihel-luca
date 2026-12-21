module

public import KihelFareyCases_2649_2659
public import KihelFareyCases_2659_2669
public import KihelFareyCases_2669_2679
public import KihelFareyCases_2679_2689
public import KihelFareyCases_2689_2699
public import KihelFareyCases_2699_2709
public import KihelFareyCases_2709_2719
public import KihelFareyCases_2719_2729
public import KihelFareyCases_2729_2739
public import KihelFareyCases_2739_2749
public import KihelFareyCases_2749_2759
public import KihelFareyCases_2759_2769

public section
namespace KihelFarey
theorem band_2649_2769 {n Q y : Nat} (lo : 2649 ≤ n) (hi : n < 2769) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop2659 : n<2659
  · exact band_2649_2659 (by omega) stop2659 hQ hd
  by_cases stop2669 : n<2669
  · exact band_2659_2669 (by omega) stop2669 hQ hd
  by_cases stop2679 : n<2679
  · exact band_2669_2679 (by omega) stop2679 hQ hd
  by_cases stop2689 : n<2689
  · exact band_2679_2689 (by omega) stop2689 hQ hd
  by_cases stop2699 : n<2699
  · exact band_2689_2699 (by omega) stop2699 hQ hd
  by_cases stop2709 : n<2709
  · exact band_2699_2709 (by omega) stop2709 hQ hd
  by_cases stop2719 : n<2719
  · exact band_2709_2719 (by omega) stop2719 hQ hd
  by_cases stop2729 : n<2729
  · exact band_2719_2729 (by omega) stop2729 hQ hd
  by_cases stop2739 : n<2739
  · exact band_2729_2739 (by omega) stop2739 hQ hd
  by_cases stop2749 : n<2749
  · exact band_2739_2749 (by omega) stop2749 hQ hd
  by_cases stop2759 : n<2759
  · exact band_2749_2759 (by omega) stop2759 hQ hd
  exact band_2759_2769 (by omega) hi hQ hd
end KihelFarey
