module

public import KihelFareyCases_7329_7339
public import KihelFareyCases_7339_7349
public import KihelFareyCases_7349_7359
public import KihelFareyCases_7359_7369
public import KihelFareyCases_7369_7379
public import KihelFareyCases_7379_7389
public import KihelFareyCases_7389_7399
public import KihelFareyCases_7399_7409
public import KihelFareyCases_7409_7419
public import KihelFareyCases_7419_7429
public import KihelFareyCases_7429_7439
public import KihelFareyCases_7439_7449

public section
namespace KihelFarey
theorem band_7329_7449 {n Q y : Nat} (lo : 7329 ≤ n) (hi : n < 7449) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop7339 : n<7339
  · exact band_7329_7339 (by omega) stop7339 hQ hd
  by_cases stop7349 : n<7349
  · exact band_7339_7349 (by omega) stop7349 hQ hd
  by_cases stop7359 : n<7359
  · exact band_7349_7359 (by omega) stop7359 hQ hd
  by_cases stop7369 : n<7369
  · exact band_7359_7369 (by omega) stop7369 hQ hd
  by_cases stop7379 : n<7379
  · exact band_7369_7379 (by omega) stop7379 hQ hd
  by_cases stop7389 : n<7389
  · exact band_7379_7389 (by omega) stop7389 hQ hd
  by_cases stop7399 : n<7399
  · exact band_7389_7399 (by omega) stop7399 hQ hd
  by_cases stop7409 : n<7409
  · exact band_7399_7409 (by omega) stop7409 hQ hd
  by_cases stop7419 : n<7419
  · exact band_7409_7419 (by omega) stop7419 hQ hd
  by_cases stop7429 : n<7429
  · exact band_7419_7429 (by omega) stop7429 hQ hd
  by_cases stop7439 : n<7439
  · exact band_7429_7439 (by omega) stop7439 hQ hd
  exact band_7439_7449 (by omega) hi hQ hd
end KihelFarey
