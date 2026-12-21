module

public import KihelFareyCases_1569_1579
public import KihelFareyCases_1579_1589
public import KihelFareyCases_1589_1599
public import KihelFareyCases_1599_1609
public import KihelFareyCases_1609_1619
public import KihelFareyCases_1619_1629
public import KihelFareyCases_1629_1639
public import KihelFareyCases_1639_1649
public import KihelFareyCases_1649_1659
public import KihelFareyCases_1659_1669
public import KihelFareyCases_1669_1679
public import KihelFareyCases_1679_1689

public section
namespace KihelFarey
theorem band_1569_1689 {n Q y : Nat} (lo : 1569 ≤ n) (hi : n < 1689) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1579 : n<1579
  · exact band_1569_1579 (by omega) stop1579 hQ hd
  by_cases stop1589 : n<1589
  · exact band_1579_1589 (by omega) stop1589 hQ hd
  by_cases stop1599 : n<1599
  · exact band_1589_1599 (by omega) stop1599 hQ hd
  by_cases stop1609 : n<1609
  · exact band_1599_1609 (by omega) stop1609 hQ hd
  by_cases stop1619 : n<1619
  · exact band_1609_1619 (by omega) stop1619 hQ hd
  by_cases stop1629 : n<1629
  · exact band_1619_1629 (by omega) stop1629 hQ hd
  by_cases stop1639 : n<1639
  · exact band_1629_1639 (by omega) stop1639 hQ hd
  by_cases stop1649 : n<1649
  · exact band_1639_1649 (by omega) stop1649 hQ hd
  by_cases stop1659 : n<1659
  · exact band_1649_1659 (by omega) stop1659 hQ hd
  by_cases stop1669 : n<1669
  · exact band_1659_1669 (by omega) stop1669 hQ hd
  by_cases stop1679 : n<1679
  · exact band_1669_1679 (by omega) stop1679 hQ hd
  exact band_1679_1689 (by omega) hi hQ hd
end KihelFarey
