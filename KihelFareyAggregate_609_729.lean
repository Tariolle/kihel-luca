module

public import KihelFareyCases_609_619
public import KihelFareyCases_619_629
public import KihelFareyCases_629_639
public import KihelFareyCases_639_649
public import KihelFareyCases_649_659
public import KihelFareyCases_659_669
public import KihelFareyCases_669_679
public import KihelFareyCases_679_689
public import KihelFareyCases_689_699
public import KihelFareyCases_699_709
public import KihelFareyCases_709_719
public import KihelFareyCases_719_729

public section
namespace KihelFarey
theorem band_609_729 {n Q y : Nat} (lo : 609 ≤ n) (hi : n < 729) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop619 : n<619
  · exact band_609_619 (by omega) stop619 hQ hd
  by_cases stop629 : n<629
  · exact band_619_629 (by omega) stop629 hQ hd
  by_cases stop639 : n<639
  · exact band_629_639 (by omega) stop639 hQ hd
  by_cases stop649 : n<649
  · exact band_639_649 (by omega) stop649 hQ hd
  by_cases stop659 : n<659
  · exact band_649_659 (by omega) stop659 hQ hd
  by_cases stop669 : n<669
  · exact band_659_669 (by omega) stop669 hQ hd
  by_cases stop679 : n<679
  · exact band_669_679 (by omega) stop679 hQ hd
  by_cases stop689 : n<689
  · exact band_679_689 (by omega) stop689 hQ hd
  by_cases stop699 : n<699
  · exact band_689_699 (by omega) stop699 hQ hd
  by_cases stop709 : n<709
  · exact band_699_709 (by omega) stop709 hQ hd
  by_cases stop719 : n<719
  · exact band_709_719 (by omega) stop719 hQ hd
  exact band_719_729 (by omega) hi hQ hd
end KihelFarey
