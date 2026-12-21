module

public import KihelFareyCases_6609_6619
public import KihelFareyCases_6619_6629
public import KihelFareyCases_6629_6639
public import KihelFareyCases_6639_6649
public import KihelFareyCases_6649_6659
public import KihelFareyCases_6659_6669
public import KihelFareyCases_6669_6679
public import KihelFareyCases_6679_6689
public import KihelFareyCases_6689_6699
public import KihelFareyCases_6699_6709
public import KihelFareyCases_6709_6719
public import KihelFareyCases_6719_6729

public section
namespace KihelFarey
theorem band_6609_6729 {n Q y : Nat} (lo : 6609 ≤ n) (hi : n < 6729) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop6619 : n<6619
  · exact band_6609_6619 (by omega) stop6619 hQ hd
  by_cases stop6629 : n<6629
  · exact band_6619_6629 (by omega) stop6629 hQ hd
  by_cases stop6639 : n<6639
  · exact band_6629_6639 (by omega) stop6639 hQ hd
  by_cases stop6649 : n<6649
  · exact band_6639_6649 (by omega) stop6649 hQ hd
  by_cases stop6659 : n<6659
  · exact band_6649_6659 (by omega) stop6659 hQ hd
  by_cases stop6669 : n<6669
  · exact band_6659_6669 (by omega) stop6669 hQ hd
  by_cases stop6679 : n<6679
  · exact band_6669_6679 (by omega) stop6679 hQ hd
  by_cases stop6689 : n<6689
  · exact band_6679_6689 (by omega) stop6689 hQ hd
  by_cases stop6699 : n<6699
  · exact band_6689_6699 (by omega) stop6699 hQ hd
  by_cases stop6709 : n<6709
  · exact band_6699_6709 (by omega) stop6709 hQ hd
  by_cases stop6719 : n<6719
  · exact band_6709_6719 (by omega) stop6719 hQ hd
  exact band_6719_6729 (by omega) hi hQ hd
end KihelFarey
