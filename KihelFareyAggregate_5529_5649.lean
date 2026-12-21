module

public import KihelFareyCases_5529_5539
public import KihelFareyCases_5539_5549
public import KihelFareyCases_5549_5559
public import KihelFareyCases_5559_5569
public import KihelFareyCases_5569_5579
public import KihelFareyCases_5579_5589
public import KihelFareyCases_5589_5599
public import KihelFareyCases_5599_5609
public import KihelFareyCases_5609_5619
public import KihelFareyCases_5619_5629
public import KihelFareyCases_5629_5639
public import KihelFareyCases_5639_5649

public section
namespace KihelFarey
theorem band_5529_5649 {n Q y : Nat} (lo : 5529 ≤ n) (hi : n < 5649) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5539 : n<5539
  · exact band_5529_5539 (by omega) stop5539 hQ hd
  by_cases stop5549 : n<5549
  · exact band_5539_5549 (by omega) stop5549 hQ hd
  by_cases stop5559 : n<5559
  · exact band_5549_5559 (by omega) stop5559 hQ hd
  by_cases stop5569 : n<5569
  · exact band_5559_5569 (by omega) stop5569 hQ hd
  by_cases stop5579 : n<5579
  · exact band_5569_5579 (by omega) stop5579 hQ hd
  by_cases stop5589 : n<5589
  · exact band_5579_5589 (by omega) stop5589 hQ hd
  by_cases stop5599 : n<5599
  · exact band_5589_5599 (by omega) stop5599 hQ hd
  by_cases stop5609 : n<5609
  · exact band_5599_5609 (by omega) stop5609 hQ hd
  by_cases stop5619 : n<5619
  · exact band_5609_5619 (by omega) stop5619 hQ hd
  by_cases stop5629 : n<5629
  · exact band_5619_5629 (by omega) stop5629 hQ hd
  by_cases stop5639 : n<5639
  · exact band_5629_5639 (by omega) stop5639 hQ hd
  exact band_5639_5649 (by omega) hi hQ hd
end KihelFarey
