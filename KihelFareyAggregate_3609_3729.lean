module

public import KihelFareyCases_3609_3619
public import KihelFareyCases_3619_3629
public import KihelFareyCases_3629_3639
public import KihelFareyCases_3639_3649
public import KihelFareyCases_3649_3659
public import KihelFareyCases_3659_3669
public import KihelFareyCases_3669_3679
public import KihelFareyCases_3679_3689
public import KihelFareyCases_3689_3699
public import KihelFareyCases_3699_3709
public import KihelFareyCases_3709_3719
public import KihelFareyCases_3719_3729

public section
namespace KihelFarey
theorem band_3609_3729 {n Q y : Nat} (lo : 3609 ≤ n) (hi : n < 3729) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3619 : n<3619
  · exact band_3609_3619 (by omega) stop3619 hQ hd
  by_cases stop3629 : n<3629
  · exact band_3619_3629 (by omega) stop3629 hQ hd
  by_cases stop3639 : n<3639
  · exact band_3629_3639 (by omega) stop3639 hQ hd
  by_cases stop3649 : n<3649
  · exact band_3639_3649 (by omega) stop3649 hQ hd
  by_cases stop3659 : n<3659
  · exact band_3649_3659 (by omega) stop3659 hQ hd
  by_cases stop3669 : n<3669
  · exact band_3659_3669 (by omega) stop3669 hQ hd
  by_cases stop3679 : n<3679
  · exact band_3669_3679 (by omega) stop3679 hQ hd
  by_cases stop3689 : n<3689
  · exact band_3679_3689 (by omega) stop3689 hQ hd
  by_cases stop3699 : n<3699
  · exact band_3689_3699 (by omega) stop3699 hQ hd
  by_cases stop3709 : n<3709
  · exact band_3699_3709 (by omega) stop3709 hQ hd
  by_cases stop3719 : n<3719
  · exact band_3709_3719 (by omega) stop3719 hQ hd
  exact band_3719_3729 (by omega) hi hQ hd
end KihelFarey
