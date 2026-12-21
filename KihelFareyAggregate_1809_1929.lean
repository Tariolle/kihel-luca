module

public import KihelFareyCases_1809_1819
public import KihelFareyCases_1819_1829
public import KihelFareyCases_1829_1839
public import KihelFareyCases_1839_1849
public import KihelFareyCases_1849_1859
public import KihelFareyCases_1859_1869
public import KihelFareyCases_1869_1879
public import KihelFareyCases_1879_1889
public import KihelFareyCases_1889_1899
public import KihelFareyCases_1899_1909
public import KihelFareyCases_1909_1919
public import KihelFareyCases_1919_1929

public section
namespace KihelFarey
theorem band_1809_1929 {n Q y : Nat} (lo : 1809 ≤ n) (hi : n < 1929) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1819 : n<1819
  · exact band_1809_1819 (by omega) stop1819 hQ hd
  by_cases stop1829 : n<1829
  · exact band_1819_1829 (by omega) stop1829 hQ hd
  by_cases stop1839 : n<1839
  · exact band_1829_1839 (by omega) stop1839 hQ hd
  by_cases stop1849 : n<1849
  · exact band_1839_1849 (by omega) stop1849 hQ hd
  by_cases stop1859 : n<1859
  · exact band_1849_1859 (by omega) stop1859 hQ hd
  by_cases stop1869 : n<1869
  · exact band_1859_1869 (by omega) stop1869 hQ hd
  by_cases stop1879 : n<1879
  · exact band_1869_1879 (by omega) stop1879 hQ hd
  by_cases stop1889 : n<1889
  · exact band_1879_1889 (by omega) stop1889 hQ hd
  by_cases stop1899 : n<1899
  · exact band_1889_1899 (by omega) stop1899 hQ hd
  by_cases stop1909 : n<1909
  · exact band_1899_1909 (by omega) stop1909 hQ hd
  by_cases stop1919 : n<1919
  · exact band_1909_1919 (by omega) stop1919 hQ hd
  exact band_1919_1929 (by omega) hi hQ hd
end KihelFarey
