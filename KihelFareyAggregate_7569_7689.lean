module

public import KihelFareyCases_7569_7579
public import KihelFareyCases_7579_7589
public import KihelFareyCases_7589_7599
public import KihelFareyCases_7599_7609
public import KihelFareyCases_7609_7619
public import KihelFareyCases_7619_7629
public import KihelFareyCases_7629_7639
public import KihelFareyCases_7639_7649
public import KihelFareyCases_7649_7659
public import KihelFareyCases_7659_7669
public import KihelFareyCases_7669_7679
public import KihelFareyCases_7679_7689

public section
namespace KihelFarey
theorem band_7569_7689 {n Q y : Nat} (lo : 7569 ≤ n) (hi : n < 7689) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7579 : n<7579
  · exact band_7569_7579 (by omega) stop7579 hQ hd
  by_cases stop7589 : n<7589
  · exact band_7579_7589 (by omega) stop7589 hQ hd
  by_cases stop7599 : n<7599
  · exact band_7589_7599 (by omega) stop7599 hQ hd
  by_cases stop7609 : n<7609
  · exact band_7599_7609 (by omega) stop7609 hQ hd
  by_cases stop7619 : n<7619
  · exact band_7609_7619 (by omega) stop7619 hQ hd
  by_cases stop7629 : n<7629
  · exact band_7619_7629 (by omega) stop7629 hQ hd
  by_cases stop7639 : n<7639
  · exact band_7629_7639 (by omega) stop7639 hQ hd
  by_cases stop7649 : n<7649
  · exact band_7639_7649 (by omega) stop7649 hQ hd
  by_cases stop7659 : n<7659
  · exact band_7649_7659 (by omega) stop7659 hQ hd
  by_cases stop7669 : n<7669
  · exact band_7659_7669 (by omega) stop7669 hQ hd
  by_cases stop7679 : n<7679
  · exact band_7669_7679 (by omega) stop7679 hQ hd
  exact band_7679_7689 (by omega) hi hQ hd
end KihelFarey
