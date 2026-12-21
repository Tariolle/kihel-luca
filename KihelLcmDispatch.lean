module

public import KihelGeneratedLcm
public import KihelDivisorsBound
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace KihelDivisors
set_option maxHeartbeats 0

private theorem rowGroup_0 (k : ℕ) (h1 : 0 ≤ k) (h2 : k < 50) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_8000
  · exact comparison_8040
  · exact comparison_8080
  · exact comparison_8120
  · exact comparison_8160
  · exact comparison_8200
  · exact comparison_8240
  · exact comparison_8280
  · exact comparison_8320
  · exact comparison_8360
  · exact comparison_8400
  · exact comparison_8440
  · exact comparison_8480
  · exact comparison_8520
  · exact comparison_8560
  · exact comparison_8600
  · exact comparison_8640
  · exact comparison_8680
  · exact comparison_8720
  · exact comparison_8760
  · exact comparison_8800
  · exact comparison_8840
  · exact comparison_8880
  · exact comparison_8920
  · exact comparison_8960
  · exact comparison_9000
  · exact comparison_9040
  · exact comparison_9080
  · exact comparison_9120
  · exact comparison_9160
  · exact comparison_9200
  · exact comparison_9240
  · exact comparison_9280
  · exact comparison_9320
  · exact comparison_9360
  · exact comparison_9400
  · exact comparison_9440
  · exact comparison_9480
  · exact comparison_9520
  · exact comparison_9560
  · exact comparison_9600
  · exact comparison_9640
  · exact comparison_9680
  · exact comparison_9720
  · exact comparison_9760
  · exact comparison_9800
  · exact comparison_9840
  · exact comparison_9880
  · exact comparison_9920
  · exact comparison_9960

private theorem rowGroup_50 (k : ℕ) (h1 : 50 ≤ k) (h2 : k < 100) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_10000
  · exact comparison_10040
  · exact comparison_10080
  · exact comparison_10120
  · exact comparison_10160
  · exact comparison_10200
  · exact comparison_10240
  · exact comparison_10280
  · exact comparison_10320
  · exact comparison_10360
  · exact comparison_10400
  · exact comparison_10440
  · exact comparison_10480
  · exact comparison_10520
  · exact comparison_10560
  · exact comparison_10600
  · exact comparison_10640
  · exact comparison_10680
  · exact comparison_10720
  · exact comparison_10760
  · exact comparison_10800
  · exact comparison_10840
  · exact comparison_10880
  · exact comparison_10920
  · exact comparison_10960
  · exact comparison_11000
  · exact comparison_11040
  · exact comparison_11080
  · exact comparison_11120
  · exact comparison_11160
  · exact comparison_11200
  · exact comparison_11240
  · exact comparison_11280
  · exact comparison_11320
  · exact comparison_11360
  · exact comparison_11400
  · exact comparison_11440
  · exact comparison_11480
  · exact comparison_11520
  · exact comparison_11560
  · exact comparison_11600
  · exact comparison_11640
  · exact comparison_11680
  · exact comparison_11720
  · exact comparison_11760
  · exact comparison_11800
  · exact comparison_11840
  · exact comparison_11880
  · exact comparison_11920
  · exact comparison_11960

private theorem rowGroup_100 (k : ℕ) (h1 : 100 ≤ k) (h2 : k < 150) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_12000
  · exact comparison_12040
  · exact comparison_12080
  · exact comparison_12120
  · exact comparison_12160
  · exact comparison_12200
  · exact comparison_12240
  · exact comparison_12280
  · exact comparison_12320
  · exact comparison_12360
  · exact comparison_12400
  · exact comparison_12440
  · exact comparison_12480
  · exact comparison_12520
  · exact comparison_12560
  · exact comparison_12600
  · exact comparison_12640
  · exact comparison_12680
  · exact comparison_12720
  · exact comparison_12760
  · exact comparison_12800
  · exact comparison_12840
  · exact comparison_12880
  · exact comparison_12920
  · exact comparison_12960
  · exact comparison_13000
  · exact comparison_13040
  · exact comparison_13080
  · exact comparison_13120
  · exact comparison_13160
  · exact comparison_13200
  · exact comparison_13240
  · exact comparison_13280
  · exact comparison_13320
  · exact comparison_13360
  · exact comparison_13400
  · exact comparison_13440
  · exact comparison_13480
  · exact comparison_13520
  · exact comparison_13560
  · exact comparison_13600
  · exact comparison_13640
  · exact comparison_13680
  · exact comparison_13720
  · exact comparison_13760
  · exact comparison_13800
  · exact comparison_13840
  · exact comparison_13880
  · exact comparison_13920
  · exact comparison_13960

private theorem rowGroup_150 (k : ℕ) (h1 : 150 ≤ k) (h2 : k < 200) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_14000
  · exact comparison_14040
  · exact comparison_14080
  · exact comparison_14120
  · exact comparison_14160
  · exact comparison_14200
  · exact comparison_14240
  · exact comparison_14280
  · exact comparison_14320
  · exact comparison_14360
  · exact comparison_14400
  · exact comparison_14440
  · exact comparison_14480
  · exact comparison_14520
  · exact comparison_14560
  · exact comparison_14600
  · exact comparison_14640
  · exact comparison_14680
  · exact comparison_14720
  · exact comparison_14760
  · exact comparison_14800
  · exact comparison_14840
  · exact comparison_14880
  · exact comparison_14920
  · exact comparison_14960
  · exact comparison_15000
  · exact comparison_15040
  · exact comparison_15080
  · exact comparison_15120
  · exact comparison_15160
  · exact comparison_15200
  · exact comparison_15240
  · exact comparison_15280
  · exact comparison_15320
  · exact comparison_15360
  · exact comparison_15400
  · exact comparison_15440
  · exact comparison_15480
  · exact comparison_15520
  · exact comparison_15560
  · exact comparison_15600
  · exact comparison_15640
  · exact comparison_15680
  · exact comparison_15720
  · exact comparison_15760
  · exact comparison_15800
  · exact comparison_15840
  · exact comparison_15880
  · exact comparison_15920
  · exact comparison_15960

private theorem rowGroup_200 (k : ℕ) (h1 : 200 ≤ k) (h2 : k < 250) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_16000
  · exact comparison_16040
  · exact comparison_16080
  · exact comparison_16120
  · exact comparison_16160
  · exact comparison_16200
  · exact comparison_16240
  · exact comparison_16280
  · exact comparison_16320
  · exact comparison_16360
  · exact comparison_16400
  · exact comparison_16440
  · exact comparison_16480
  · exact comparison_16520
  · exact comparison_16560
  · exact comparison_16600
  · exact comparison_16640
  · exact comparison_16680
  · exact comparison_16720
  · exact comparison_16760
  · exact comparison_16800
  · exact comparison_16840
  · exact comparison_16880
  · exact comparison_16920
  · exact comparison_16960
  · exact comparison_17000
  · exact comparison_17040
  · exact comparison_17080
  · exact comparison_17120
  · exact comparison_17160
  · exact comparison_17200
  · exact comparison_17240
  · exact comparison_17280
  · exact comparison_17320
  · exact comparison_17360
  · exact comparison_17400
  · exact comparison_17440
  · exact comparison_17480
  · exact comparison_17520
  · exact comparison_17560
  · exact comparison_17600
  · exact comparison_17640
  · exact comparison_17680
  · exact comparison_17720
  · exact comparison_17760
  · exact comparison_17800
  · exact comparison_17840
  · exact comparison_17880
  · exact comparison_17920
  · exact comparison_17960

private theorem rowGroup_250 (k : ℕ) (h1 : 250 ≤ k) (h2 : k < 300) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_18000
  · exact comparison_18040
  · exact comparison_18080
  · exact comparison_18120
  · exact comparison_18160
  · exact comparison_18200
  · exact comparison_18240
  · exact comparison_18280
  · exact comparison_18320
  · exact comparison_18360
  · exact comparison_18400
  · exact comparison_18440
  · exact comparison_18480
  · exact comparison_18520
  · exact comparison_18560
  · exact comparison_18600
  · exact comparison_18640
  · exact comparison_18680
  · exact comparison_18720
  · exact comparison_18760
  · exact comparison_18800
  · exact comparison_18840
  · exact comparison_18880
  · exact comparison_18920
  · exact comparison_18960
  · exact comparison_19000
  · exact comparison_19040
  · exact comparison_19080
  · exact comparison_19120
  · exact comparison_19160
  · exact comparison_19200
  · exact comparison_19240
  · exact comparison_19280
  · exact comparison_19320
  · exact comparison_19360
  · exact comparison_19400
  · exact comparison_19440
  · exact comparison_19480
  · exact comparison_19520
  · exact comparison_19560
  · exact comparison_19600
  · exact comparison_19640
  · exact comparison_19680
  · exact comparison_19720
  · exact comparison_19760
  · exact comparison_19800
  · exact comparison_19840
  · exact comparison_19880
  · exact comparison_19920
  · exact comparison_19960

private theorem rowGroup_300 (k : ℕ) (h1 : 300 ≤ k) (h2 : k < 350) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_20000
  · exact comparison_20040
  · exact comparison_20080
  · exact comparison_20120
  · exact comparison_20160
  · exact comparison_20200
  · exact comparison_20240
  · exact comparison_20280
  · exact comparison_20320
  · exact comparison_20360
  · exact comparison_20400
  · exact comparison_20440
  · exact comparison_20480
  · exact comparison_20520
  · exact comparison_20560
  · exact comparison_20600
  · exact comparison_20640
  · exact comparison_20680
  · exact comparison_20720
  · exact comparison_20760
  · exact comparison_20800
  · exact comparison_20840
  · exact comparison_20880
  · exact comparison_20920
  · exact comparison_20960
  · exact comparison_21000
  · exact comparison_21040
  · exact comparison_21080
  · exact comparison_21120
  · exact comparison_21160
  · exact comparison_21200
  · exact comparison_21240
  · exact comparison_21280
  · exact comparison_21320
  · exact comparison_21360
  · exact comparison_21400
  · exact comparison_21440
  · exact comparison_21480
  · exact comparison_21520
  · exact comparison_21560
  · exact comparison_21600
  · exact comparison_21640
  · exact comparison_21680
  · exact comparison_21720
  · exact comparison_21760
  · exact comparison_21800
  · exact comparison_21840
  · exact comparison_21880
  · exact comparison_21920
  · exact comparison_21960

private theorem rowGroup_350 (k : ℕ) (h1 : 350 ≤ k) (h2 : k < 400) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_22000
  · exact comparison_22040
  · exact comparison_22080
  · exact comparison_22120
  · exact comparison_22160
  · exact comparison_22200
  · exact comparison_22240
  · exact comparison_22280
  · exact comparison_22320
  · exact comparison_22360
  · exact comparison_22400
  · exact comparison_22440
  · exact comparison_22480
  · exact comparison_22520
  · exact comparison_22560
  · exact comparison_22600
  · exact comparison_22640
  · exact comparison_22680
  · exact comparison_22720
  · exact comparison_22760
  · exact comparison_22800
  · exact comparison_22840
  · exact comparison_22880
  · exact comparison_22920
  · exact comparison_22960
  · exact comparison_23000
  · exact comparison_23040
  · exact comparison_23080
  · exact comparison_23120
  · exact comparison_23160
  · exact comparison_23200
  · exact comparison_23240
  · exact comparison_23280
  · exact comparison_23320
  · exact comparison_23360
  · exact comparison_23400
  · exact comparison_23440
  · exact comparison_23480
  · exact comparison_23520
  · exact comparison_23560
  · exact comparison_23600
  · exact comparison_23640
  · exact comparison_23680
  · exact comparison_23720
  · exact comparison_23760
  · exact comparison_23800
  · exact comparison_23840
  · exact comparison_23880
  · exact comparison_23920
  · exact comparison_23960

private theorem rowGroup_400 (k : ℕ) (h1 : 400 ≤ k) (h2 : k < 450) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_24000
  · exact comparison_24040
  · exact comparison_24080
  · exact comparison_24120
  · exact comparison_24160
  · exact comparison_24200
  · exact comparison_24240
  · exact comparison_24280
  · exact comparison_24320
  · exact comparison_24360
  · exact comparison_24400
  · exact comparison_24440
  · exact comparison_24480
  · exact comparison_24520
  · exact comparison_24560
  · exact comparison_24600
  · exact comparison_24640
  · exact comparison_24680
  · exact comparison_24720
  · exact comparison_24760
  · exact comparison_24800
  · exact comparison_24840
  · exact comparison_24880
  · exact comparison_24920
  · exact comparison_24960
  · exact comparison_25000
  · exact comparison_25040
  · exact comparison_25080
  · exact comparison_25120
  · exact comparison_25160
  · exact comparison_25200
  · exact comparison_25240
  · exact comparison_25280
  · exact comparison_25320
  · exact comparison_25360
  · exact comparison_25400
  · exact comparison_25440
  · exact comparison_25480
  · exact comparison_25520
  · exact comparison_25560
  · exact comparison_25600
  · exact comparison_25640
  · exact comparison_25680
  · exact comparison_25720
  · exact comparison_25760
  · exact comparison_25800
  · exact comparison_25840
  · exact comparison_25880
  · exact comparison_25920
  · exact comparison_25960

private theorem rowGroup_450 (k : ℕ) (h1 : 450 ≤ k) (h2 : k < 500) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_26000
  · exact comparison_26040
  · exact comparison_26080
  · exact comparison_26120
  · exact comparison_26160
  · exact comparison_26200
  · exact comparison_26240
  · exact comparison_26280
  · exact comparison_26320
  · exact comparison_26360
  · exact comparison_26400
  · exact comparison_26440
  · exact comparison_26480
  · exact comparison_26520
  · exact comparison_26560
  · exact comparison_26600
  · exact comparison_26640
  · exact comparison_26680
  · exact comparison_26720
  · exact comparison_26760
  · exact comparison_26800
  · exact comparison_26840
  · exact comparison_26880
  · exact comparison_26920
  · exact comparison_26960
  · exact comparison_27000
  · exact comparison_27040
  · exact comparison_27080
  · exact comparison_27120
  · exact comparison_27160
  · exact comparison_27200
  · exact comparison_27240
  · exact comparison_27280
  · exact comparison_27320
  · exact comparison_27360
  · exact comparison_27400
  · exact comparison_27440
  · exact comparison_27480
  · exact comparison_27520
  · exact comparison_27560
  · exact comparison_27600
  · exact comparison_27640
  · exact comparison_27680
  · exact comparison_27720
  · exact comparison_27760
  · exact comparison_27800
  · exact comparison_27840
  · exact comparison_27880
  · exact comparison_27920
  · exact comparison_27960

private theorem rowGroup_500 (k : ℕ) (h1 : 500 ≤ k) (h2 : k < 550) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_28000
  · exact comparison_28040
  · exact comparison_28080
  · exact comparison_28120
  · exact comparison_28160
  · exact comparison_28200
  · exact comparison_28240
  · exact comparison_28280
  · exact comparison_28320
  · exact comparison_28360
  · exact comparison_28400
  · exact comparison_28440
  · exact comparison_28480
  · exact comparison_28520
  · exact comparison_28560
  · exact comparison_28600
  · exact comparison_28640
  · exact comparison_28680
  · exact comparison_28720
  · exact comparison_28760
  · exact comparison_28800
  · exact comparison_28840
  · exact comparison_28880
  · exact comparison_28920
  · exact comparison_28960
  · exact comparison_29000
  · exact comparison_29040
  · exact comparison_29080
  · exact comparison_29120
  · exact comparison_29160
  · exact comparison_29200
  · exact comparison_29240
  · exact comparison_29280
  · exact comparison_29320
  · exact comparison_29360
  · exact comparison_29400
  · exact comparison_29440
  · exact comparison_29480
  · exact comparison_29520
  · exact comparison_29560
  · exact comparison_29600
  · exact comparison_29640
  · exact comparison_29680
  · exact comparison_29720
  · exact comparison_29760
  · exact comparison_29800
  · exact comparison_29840
  · exact comparison_29880
  · exact comparison_29920
  · exact comparison_29960

private theorem rowGroup_550 (k : ℕ) (h1 : 550 ≤ k) (h2 : k < 600) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_30000
  · exact comparison_30040
  · exact comparison_30080
  · exact comparison_30120
  · exact comparison_30160
  · exact comparison_30200
  · exact comparison_30240
  · exact comparison_30280
  · exact comparison_30320
  · exact comparison_30360
  · exact comparison_30400
  · exact comparison_30440
  · exact comparison_30480
  · exact comparison_30520
  · exact comparison_30560
  · exact comparison_30600
  · exact comparison_30640
  · exact comparison_30680
  · exact comparison_30720
  · exact comparison_30760
  · exact comparison_30800
  · exact comparison_30840
  · exact comparison_30880
  · exact comparison_30920
  · exact comparison_30960
  · exact comparison_31000
  · exact comparison_31040
  · exact comparison_31080
  · exact comparison_31120
  · exact comparison_31160
  · exact comparison_31200
  · exact comparison_31240
  · exact comparison_31280
  · exact comparison_31320
  · exact comparison_31360
  · exact comparison_31400
  · exact comparison_31440
  · exact comparison_31480
  · exact comparison_31520
  · exact comparison_31560
  · exact comparison_31600
  · exact comparison_31640
  · exact comparison_31680
  · exact comparison_31720
  · exact comparison_31760
  · exact comparison_31800
  · exact comparison_31840
  · exact comparison_31880
  · exact comparison_31920
  · exact comparison_31960

private theorem rowGroup_600 (k : ℕ) (h1 : 600 ≤ k) (h2 : k < 650) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_32000
  · exact comparison_32040
  · exact comparison_32080
  · exact comparison_32120
  · exact comparison_32160
  · exact comparison_32200
  · exact comparison_32240
  · exact comparison_32280
  · exact comparison_32320
  · exact comparison_32360
  · exact comparison_32400
  · exact comparison_32440
  · exact comparison_32480
  · exact comparison_32520
  · exact comparison_32560
  · exact comparison_32600
  · exact comparison_32640
  · exact comparison_32680
  · exact comparison_32720
  · exact comparison_32760
  · exact comparison_32800
  · exact comparison_32840
  · exact comparison_32880
  · exact comparison_32920
  · exact comparison_32960
  · exact comparison_33000
  · exact comparison_33040
  · exact comparison_33080
  · exact comparison_33120
  · exact comparison_33160
  · exact comparison_33200
  · exact comparison_33240
  · exact comparison_33280
  · exact comparison_33320
  · exact comparison_33360
  · exact comparison_33400
  · exact comparison_33440
  · exact comparison_33480
  · exact comparison_33520
  · exact comparison_33560
  · exact comparison_33600
  · exact comparison_33640
  · exact comparison_33680
  · exact comparison_33720
  · exact comparison_33760
  · exact comparison_33800
  · exact comparison_33840
  · exact comparison_33880
  · exact comparison_33920
  · exact comparison_33960

private theorem rowGroup_650 (k : ℕ) (h1 : 650 ≤ k) (h2 : k < 700) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_34000
  · exact comparison_34040
  · exact comparison_34080
  · exact comparison_34120
  · exact comparison_34160
  · exact comparison_34200
  · exact comparison_34240
  · exact comparison_34280
  · exact comparison_34320
  · exact comparison_34360
  · exact comparison_34400
  · exact comparison_34440
  · exact comparison_34480
  · exact comparison_34520
  · exact comparison_34560
  · exact comparison_34600
  · exact comparison_34640
  · exact comparison_34680
  · exact comparison_34720
  · exact comparison_34760
  · exact comparison_34800
  · exact comparison_34840
  · exact comparison_34880
  · exact comparison_34920
  · exact comparison_34960
  · exact comparison_35000
  · exact comparison_35040
  · exact comparison_35080
  · exact comparison_35120
  · exact comparison_35160
  · exact comparison_35200
  · exact comparison_35240
  · exact comparison_35280
  · exact comparison_35320
  · exact comparison_35360
  · exact comparison_35400
  · exact comparison_35440
  · exact comparison_35480
  · exact comparison_35520
  · exact comparison_35560
  · exact comparison_35600
  · exact comparison_35640
  · exact comparison_35680
  · exact comparison_35720
  · exact comparison_35760
  · exact comparison_35800
  · exact comparison_35840
  · exact comparison_35880
  · exact comparison_35920
  · exact comparison_35960

private theorem rowGroup_700 (k : ℕ) (h1 : 700 ≤ k) (h2 : k < 750) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_36000
  · exact comparison_36040
  · exact comparison_36080
  · exact comparison_36120
  · exact comparison_36160
  · exact comparison_36200
  · exact comparison_36240
  · exact comparison_36280
  · exact comparison_36320
  · exact comparison_36360
  · exact comparison_36400
  · exact comparison_36440
  · exact comparison_36480
  · exact comparison_36520
  · exact comparison_36560
  · exact comparison_36600
  · exact comparison_36640
  · exact comparison_36680
  · exact comparison_36720
  · exact comparison_36760
  · exact comparison_36800
  · exact comparison_36840
  · exact comparison_36880
  · exact comparison_36920
  · exact comparison_36960
  · exact comparison_37000
  · exact comparison_37040
  · exact comparison_37080
  · exact comparison_37120
  · exact comparison_37160
  · exact comparison_37200
  · exact comparison_37240
  · exact comparison_37280
  · exact comparison_37320
  · exact comparison_37360
  · exact comparison_37400
  · exact comparison_37440
  · exact comparison_37480
  · exact comparison_37520
  · exact comparison_37560
  · exact comparison_37600
  · exact comparison_37640
  · exact comparison_37680
  · exact comparison_37720
  · exact comparison_37760
  · exact comparison_37800
  · exact comparison_37840
  · exact comparison_37880
  · exact comparison_37920
  · exact comparison_37960

private theorem rowGroup_750 (k : ℕ) (h1 : 750 ≤ k) (h2 : k < 800) : Row (8000+40*k) := by
  interval_cases k
  · exact comparison_38000
  · exact comparison_38040
  · exact comparison_38080
  · exact comparison_38120
  · exact comparison_38160
  · exact comparison_38200
  · exact comparison_38240
  · exact comparison_38280
  · exact comparison_38320
  · exact comparison_38360
  · exact comparison_38400
  · exact comparison_38440
  · exact comparison_38480
  · exact comparison_38520
  · exact comparison_38560
  · exact comparison_38600
  · exact comparison_38640
  · exact comparison_38680
  · exact comparison_38720
  · exact comparison_38760
  · exact comparison_38800
  · exact comparison_38840
  · exact comparison_38880
  · exact comparison_38920
  · exact comparison_38960
  · exact comparison_39000
  · exact comparison_39040
  · exact comparison_39080
  · exact comparison_39120
  · exact comparison_39160
  · exact comparison_39200
  · exact comparison_39240
  · exact comparison_39280
  · exact comparison_39320
  · exact comparison_39360
  · exact comparison_39400
  · exact comparison_39440
  · exact comparison_39480
  · exact comparison_39520
  · exact comparison_39560
  · exact comparison_39600
  · exact comparison_39640
  · exact comparison_39680
  · exact comparison_39720
  · exact comparison_39760
  · exact comparison_39800
  · exact comparison_39840
  · exact comparison_39880
  · exact comparison_39920
  · exact comparison_39960

theorem all_rows (a : ℕ) (h1 : 8000 ≤ a) (h2 : a < 40000) (h40 : 40 ∣ a) : Row a := by
  let k := a/40 - 200
  have he : a = 8000+40*k := by
    have hh := Nat.mul_div_cancel' h40
    dsimp [k]
    omega
  have hK : k < 800 := by omega
  rw [he]
  by_cases h_0 : k < 50
  · exact rowGroup_0 k (by omega) h_0
  by_cases h_50 : k < 100
  · exact rowGroup_50 k (by omega) h_50
  by_cases h_100 : k < 150
  · exact rowGroup_100 k (by omega) h_100
  by_cases h_150 : k < 200
  · exact rowGroup_150 k (by omega) h_150
  by_cases h_200 : k < 250
  · exact rowGroup_200 k (by omega) h_200
  by_cases h_250 : k < 300
  · exact rowGroup_250 k (by omega) h_250
  by_cases h_300 : k < 350
  · exact rowGroup_300 k (by omega) h_300
  by_cases h_350 : k < 400
  · exact rowGroup_350 k (by omega) h_350
  by_cases h_400 : k < 450
  · exact rowGroup_400 k (by omega) h_400
  by_cases h_450 : k < 500
  · exact rowGroup_450 k (by omega) h_450
  by_cases h_500 : k < 550
  · exact rowGroup_500 k (by omega) h_500
  by_cases h_550 : k < 600
  · exact rowGroup_550 k (by omega) h_550
  by_cases h_600 : k < 650
  · exact rowGroup_600 k (by omega) h_600
  by_cases h_650 : k < 700
  · exact rowGroup_650 k (by omega) h_650
  by_cases h_700 : k < 750
  · exact rowGroup_700 k (by omega) h_700
  exact rowGroup_750 k (by omega) hK

theorem bound_8000 {n Q y : ℕ} (hQ : 0 < Q) (hd : Q ∣ T n)
    (h : n.factorial/Q+1=y^2) : n < 8000 :=
  bound_8000_of_rows all_rows hQ hd h

#print axioms all_rows
#print axioms bound_8000
end KihelDivisors
