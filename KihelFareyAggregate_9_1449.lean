module

public import KihelFareyAggregate_9_129
public import KihelFareyAggregate_129_249
public import KihelFareyAggregate_249_369
public import KihelFareyAggregate_369_489
public import KihelFareyAggregate_489_609
public import KihelFareyAggregate_609_729
public import KihelFareyAggregate_729_849
public import KihelFareyAggregate_849_969
public import KihelFareyAggregate_969_1089
public import KihelFareyAggregate_1089_1209
public import KihelFareyAggregate_1209_1329
public import KihelFareyAggregate_1329_1449

public section
namespace KihelFarey
theorem band_9_1449 {n Q y : Nat} (lo : 9 ≤ n) (hi : n < 1449) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop129 : n<129
  · exact band_9_129 (by omega) stop129 hQ hd
  by_cases stop249 : n<249
  · exact band_129_249 (by omega) stop249 hQ hd
  by_cases stop369 : n<369
  · exact band_249_369 (by omega) stop369 hQ hd
  by_cases stop489 : n<489
  · exact band_369_489 (by omega) stop489 hQ hd
  by_cases stop609 : n<609
  · exact band_489_609 (by omega) stop609 hQ hd
  by_cases stop729 : n<729
  · exact band_609_729 (by omega) stop729 hQ hd
  by_cases stop849 : n<849
  · exact band_729_849 (by omega) stop849 hQ hd
  by_cases stop969 : n<969
  · exact band_849_969 (by omega) stop969 hQ hd
  by_cases stop1089 : n<1089
  · exact band_969_1089 (by omega) stop1089 hQ hd
  by_cases stop1209 : n<1209
  · exact band_1089_1209 (by omega) stop1209 hQ hd
  by_cases stop1329 : n<1329
  · exact band_1209_1329 (by omega) stop1329 hQ hd
  exact band_1329_1449 (by omega) hi hQ hd
end KihelFarey
