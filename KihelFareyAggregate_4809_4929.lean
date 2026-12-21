module

public import KihelFareyCases_4809_4819
public import KihelFareyCases_4819_4829
public import KihelFareyCases_4829_4839
public import KihelFareyCases_4839_4849
public import KihelFareyCases_4849_4859
public import KihelFareyCases_4859_4869
public import KihelFareyCases_4869_4879
public import KihelFareyCases_4879_4889
public import KihelFareyCases_4889_4899
public import KihelFareyCases_4899_4909
public import KihelFareyCases_4909_4919
public import KihelFareyCases_4919_4929

public section
namespace KihelFarey
theorem band_4809_4929 {n Q y : Nat} (lo : 4809 ≤ n) (hi : n < 4929) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop4819 : n<4819
  · exact band_4809_4819 (by omega) stop4819 hQ hd
  by_cases stop4829 : n<4829
  · exact band_4819_4829 (by omega) stop4829 hQ hd
  by_cases stop4839 : n<4839
  · exact band_4829_4839 (by omega) stop4839 hQ hd
  by_cases stop4849 : n<4849
  · exact band_4839_4849 (by omega) stop4849 hQ hd
  by_cases stop4859 : n<4859
  · exact band_4849_4859 (by omega) stop4859 hQ hd
  by_cases stop4869 : n<4869
  · exact band_4859_4869 (by omega) stop4869 hQ hd
  by_cases stop4879 : n<4879
  · exact band_4869_4879 (by omega) stop4879 hQ hd
  by_cases stop4889 : n<4889
  · exact band_4879_4889 (by omega) stop4889 hQ hd
  by_cases stop4899 : n<4899
  · exact band_4889_4899 (by omega) stop4899 hQ hd
  by_cases stop4909 : n<4909
  · exact band_4899_4909 (by omega) stop4909 hQ hd
  by_cases stop4919 : n<4919
  · exact band_4909_4919 (by omega) stop4919 hQ hd
  exact band_4919_4929 (by omega) hi hQ hd
end KihelFarey
