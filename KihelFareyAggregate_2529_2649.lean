module

public import KihelFareyCases_2529_2539
public import KihelFareyCases_2539_2549
public import KihelFareyCases_2549_2559
public import KihelFareyCases_2559_2569
public import KihelFareyCases_2569_2579
public import KihelFareyCases_2579_2589
public import KihelFareyCases_2589_2599
public import KihelFareyCases_2599_2609
public import KihelFareyCases_2609_2619
public import KihelFareyCases_2619_2629
public import KihelFareyCases_2629_2639
public import KihelFareyCases_2639_2649

public section
namespace KihelFarey
theorem band_2529_2649 {n Q y : Nat} (lo : 2529 ≤ n) (hi : n < 2649) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop2539 : n<2539
  · exact band_2529_2539 (by omega) stop2539 hQ hd
  by_cases stop2549 : n<2549
  · exact band_2539_2549 (by omega) stop2549 hQ hd
  by_cases stop2559 : n<2559
  · exact band_2549_2559 (by omega) stop2559 hQ hd
  by_cases stop2569 : n<2569
  · exact band_2559_2569 (by omega) stop2569 hQ hd
  by_cases stop2579 : n<2579
  · exact band_2569_2579 (by omega) stop2579 hQ hd
  by_cases stop2589 : n<2589
  · exact band_2579_2589 (by omega) stop2589 hQ hd
  by_cases stop2599 : n<2599
  · exact band_2589_2599 (by omega) stop2599 hQ hd
  by_cases stop2609 : n<2609
  · exact band_2599_2609 (by omega) stop2609 hQ hd
  by_cases stop2619 : n<2619
  · exact band_2609_2619 (by omega) stop2619 hQ hd
  by_cases stop2629 : n<2629
  · exact band_2619_2629 (by omega) stop2629 hQ hd
  by_cases stop2639 : n<2639
  · exact band_2629_2639 (by omega) stop2639 hQ hd
  exact band_2639_2649 (by omega) hi hQ hd
end KihelFarey
