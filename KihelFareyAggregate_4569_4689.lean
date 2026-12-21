module

public import KihelFareyCases_4569_4579
public import KihelFareyCases_4579_4589
public import KihelFareyCases_4589_4599
public import KihelFareyCases_4599_4609
public import KihelFareyCases_4609_4619
public import KihelFareyCases_4619_4629
public import KihelFareyCases_4629_4639
public import KihelFareyCases_4639_4649
public import KihelFareyCases_4649_4659
public import KihelFareyCases_4659_4669
public import KihelFareyCases_4669_4679
public import KihelFareyCases_4679_4689

public section
namespace KihelFarey
theorem band_4569_4689 {n Q y : Nat} (lo : 4569 ≤ n) (hi : n < 4689) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4579 : n<4579
  · exact band_4569_4579 (by omega) stop4579 hQ hd
  by_cases stop4589 : n<4589
  · exact band_4579_4589 (by omega) stop4589 hQ hd
  by_cases stop4599 : n<4599
  · exact band_4589_4599 (by omega) stop4599 hQ hd
  by_cases stop4609 : n<4609
  · exact band_4599_4609 (by omega) stop4609 hQ hd
  by_cases stop4619 : n<4619
  · exact band_4609_4619 (by omega) stop4619 hQ hd
  by_cases stop4629 : n<4629
  · exact band_4619_4629 (by omega) stop4629 hQ hd
  by_cases stop4639 : n<4639
  · exact band_4629_4639 (by omega) stop4639 hQ hd
  by_cases stop4649 : n<4649
  · exact band_4639_4649 (by omega) stop4649 hQ hd
  by_cases stop4659 : n<4659
  · exact band_4649_4659 (by omega) stop4659 hQ hd
  by_cases stop4669 : n<4669
  · exact band_4659_4669 (by omega) stop4669 hQ hd
  by_cases stop4679 : n<4679
  · exact band_4669_4679 (by omega) stop4679 hQ hd
  exact band_4679_4689 (by omega) hi hQ hd
end KihelFarey
