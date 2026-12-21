module

public import KihelFareyAggregate_5769_5889
public import KihelFareyAggregate_5889_6009
public import KihelFareyAggregate_6009_6129
public import KihelFareyAggregate_6129_6249
public import KihelFareyAggregate_6249_6369
public import KihelFareyAggregate_6369_6489
public import KihelFareyAggregate_6489_6609
public import KihelFareyAggregate_6609_6729
public import KihelFareyAggregate_6729_6849
public import KihelFareyAggregate_6849_6969
public import KihelFareyAggregate_6969_7089
public import KihelFareyAggregate_7089_7209

public section
namespace KihelFarey
theorem band_5769_7209 {n Q y : Nat} (lo : 5769 ≤ n) (hi : n < 7209) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop5889 : n<5889
  · exact band_5769_5889 (by omega) stop5889 hQ hd
  by_cases stop6009 : n<6009
  · exact band_5889_6009 (by omega) stop6009 hQ hd
  by_cases stop6129 : n<6129
  · exact band_6009_6129 (by omega) stop6129 hQ hd
  by_cases stop6249 : n<6249
  · exact band_6129_6249 (by omega) stop6249 hQ hd
  by_cases stop6369 : n<6369
  · exact band_6249_6369 (by omega) stop6369 hQ hd
  by_cases stop6489 : n<6489
  · exact band_6369_6489 (by omega) stop6489 hQ hd
  by_cases stop6609 : n<6609
  · exact band_6489_6609 (by omega) stop6609 hQ hd
  by_cases stop6729 : n<6729
  · exact band_6609_6729 (by omega) stop6729 hQ hd
  by_cases stop6849 : n<6849
  · exact band_6729_6849 (by omega) stop6849 hQ hd
  by_cases stop6969 : n<6969
  · exact band_6849_6969 (by omega) stop6969 hQ hd
  by_cases stop7089 : n<7089
  · exact band_6969_7089 (by omega) stop7089 hQ hd
  exact band_7089_7209 (by omega) hi hQ hd
end KihelFarey
