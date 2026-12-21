module

public import KihelFareyCases_9_19
public import KihelFareyCases_19_29
public import KihelFareyCases_29_39
public import KihelFareyCases_39_49
public import KihelFareyCases_49_59
public import KihelFareyCases_59_69
public import KihelFareyCases_69_79
public import KihelFareyCases_79_89
public import KihelFareyCases_89_99
public import KihelFareyCases_99_109
public import KihelFareyCases_109_119
public import KihelFareyCases_119_129

public section
namespace KihelFarey
theorem band_9_129 {n Q y : Nat} (lo : 9 ≤ n) (hi : n < 129) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop19 : n<19
  · exact band_9_19 (by omega) stop19 hQ hd
  by_cases stop29 : n<29
  · exact band_19_29 (by omega) stop29 hQ hd
  by_cases stop39 : n<39
  · exact band_29_39 (by omega) stop39 hQ hd
  by_cases stop49 : n<49
  · exact band_39_49 (by omega) stop49 hQ hd
  by_cases stop59 : n<59
  · exact band_49_59 (by omega) stop59 hQ hd
  by_cases stop69 : n<69
  · exact band_59_69 (by omega) stop69 hQ hd
  by_cases stop79 : n<79
  · exact band_69_79 (by omega) stop79 hQ hd
  by_cases stop89 : n<89
  · exact band_79_89 (by omega) stop89 hQ hd
  by_cases stop99 : n<99
  · exact band_89_99 (by omega) stop99 hQ hd
  by_cases stop109 : n<109
  · exact band_99_109 (by omega) stop109 hQ hd
  by_cases stop119 : n<119
  · exact band_109_119 (by omega) stop119 hQ hd
  exact band_119_129 (by omega) hi hQ hd
end KihelFarey
