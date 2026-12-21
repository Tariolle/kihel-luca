module

public import KihelFareyAggregate_2889_3009
public import KihelFareyAggregate_3009_3129
public import KihelFareyAggregate_3129_3249
public import KihelFareyAggregate_3249_3369
public import KihelFareyAggregate_3369_3489
public import KihelFareyAggregate_3489_3609
public import KihelFareyAggregate_3609_3729
public import KihelFareyAggregate_3729_3849
public import KihelFareyAggregate_3849_3969
public import KihelFareyAggregate_3969_4089
public import KihelFareyAggregate_4089_4209
public import KihelFareyAggregate_4209_4329

public section
namespace KihelFarey
theorem band_2889_4329 {n Q y : Nat} (lo : 2889 ≤ n) (hi : n < 4329) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop3009 : n<3009
  · exact band_2889_3009 (by omega) stop3009 hQ hd
  by_cases stop3129 : n<3129
  · exact band_3009_3129 (by omega) stop3129 hQ hd
  by_cases stop3249 : n<3249
  · exact band_3129_3249 (by omega) stop3249 hQ hd
  by_cases stop3369 : n<3369
  · exact band_3249_3369 (by omega) stop3369 hQ hd
  by_cases stop3489 : n<3489
  · exact band_3369_3489 (by omega) stop3489 hQ hd
  by_cases stop3609 : n<3609
  · exact band_3489_3609 (by omega) stop3609 hQ hd
  by_cases stop3729 : n<3729
  · exact band_3609_3729 (by omega) stop3729 hQ hd
  by_cases stop3849 : n<3849
  · exact band_3729_3849 (by omega) stop3849 hQ hd
  by_cases stop3969 : n<3969
  · exact band_3849_3969 (by omega) stop3969 hQ hd
  by_cases stop4089 : n<4089
  · exact band_3969_4089 (by omega) stop4089 hQ hd
  by_cases stop4209 : n<4209
  · exact band_4089_4209 (by omega) stop4209 hQ hd
  exact band_4209_4329 (by omega) hi hQ hd
end KihelFarey
