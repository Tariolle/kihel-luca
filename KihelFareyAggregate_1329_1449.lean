module

public import KihelFareyCases_1329_1339
public import KihelFareyCases_1339_1349
public import KihelFareyCases_1349_1359
public import KihelFareyCases_1359_1369
public import KihelFareyCases_1369_1379
public import KihelFareyCases_1379_1389
public import KihelFareyCases_1389_1399
public import KihelFareyCases_1399_1409
public import KihelFareyCases_1409_1419
public import KihelFareyCases_1419_1429
public import KihelFareyCases_1429_1439
public import KihelFareyCases_1439_1449

public section
namespace KihelFarey
theorem band_1329_1449 {n Q y : Nat} (lo : 1329 ≤ n) (hi : n < 1449) (hQ : 0 < Q) (hd : Q ∣ divProd n) : factorial n/Q+1 ≠ y^2 := by
  by_cases stop1339 : n<1339
  · exact band_1329_1339 (by omega) stop1339 hQ hd
  by_cases stop1349 : n<1349
  · exact band_1339_1349 (by omega) stop1349 hQ hd
  by_cases stop1359 : n<1359
  · exact band_1349_1359 (by omega) stop1359 hQ hd
  by_cases stop1369 : n<1369
  · exact band_1359_1369 (by omega) stop1369 hQ hd
  by_cases stop1379 : n<1379
  · exact band_1369_1379 (by omega) stop1379 hQ hd
  by_cases stop1389 : n<1389
  · exact band_1379_1389 (by omega) stop1389 hQ hd
  by_cases stop1399 : n<1399
  · exact band_1389_1399 (by omega) stop1399 hQ hd
  by_cases stop1409 : n<1409
  · exact band_1399_1409 (by omega) stop1409 hQ hd
  by_cases stop1419 : n<1419
  · exact band_1409_1419 (by omega) stop1419 hQ hd
  by_cases stop1429 : n<1429
  · exact band_1419_1429 (by omega) stop1429 hQ hd
  by_cases stop1439 : n<1439
  · exact band_1429_1439 (by omega) stop1439 hQ hd
  exact band_1439_1449 (by omega) hi hQ hd
end KihelFarey
