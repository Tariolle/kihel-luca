module

public import Threshold0
public import Threshold20
public import Threshold40
public import Threshold60
public import Threshold80
public import Threshold100
public import Threshold120
public import Threshold140
public import Threshold160
public import Threshold180
public import Threshold200
public import Threshold220
public import Threshold240
public import Threshold260
public import Threshold280
public import Threshold300
public import Threshold320
public import Threshold340
public import Threshold360
public import Threshold380
public import Threshold400
public import Threshold420
public import Threshold440
public import Threshold460
public import Threshold480
public import Threshold500
public import Threshold520
public import Threshold540
public import Threshold560
public import Threshold580
public import Threshold600
public import Threshold620
public import Threshold640
public import Threshold660
public import Threshold680
public import Threshold700
public import Threshold720
public import Threshold740
public import Threshold760
public import Threshold780
public import KihelDivisorsBound
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace KihelDivisors
set_option maxHeartbeats 0

def Row (a : ℕ) : Prop := 736*6932*((extend 1 0 (a+40)).log2+1) < 5400000*a + 6931*(264*(extend 1 0 (a/2)).log2 + 72*(extend 1 0 (a/3)).log2 + 72*(extend 1 0 (a/4)).log2 + 58*(extend 1 0 (a/5)).log2 + 40*(extend 1 0 (a/6)).log2 + 31*(extend 1 0 (a/7)).log2 + 26*(extend 1 0 (a/8)).log2 + 19*(extend 1 0 (a/9)).log2 + 16*(extend 1 0 (a/10)).log2)

private theorem rowGroup_0 (k : ℕ) (h1 : 0 ≤ k) (h2 : k < 50) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*0 = 8000 from by decide]
    simp only [Row, show 8000+40 = 8040 from by decide, show 8000/2 = 4000 from by decide, show 8000/3 = 2666 from by decide, show 8000/4 = 2000 from by decide, show 8000/5 = 1600 from by decide, show 8000/6 = 1333 from by decide, show 8000/7 = 1142 from by decide, show 8000/8 = 1000 from by decide, show 8000/9 = 888 from by decide, show 8000/10 = 800 from by decide]
    exact comparison_8000
  · rw [show 8000+40*1 = 8040 from by decide]
    simp only [Row, show 8040+40 = 8080 from by decide, show 8040/2 = 4020 from by decide, show 8040/3 = 2680 from by decide, show 8040/4 = 2010 from by decide, show 8040/5 = 1608 from by decide, show 8040/6 = 1340 from by decide, show 8040/7 = 1148 from by decide, show 8040/8 = 1005 from by decide, show 8040/9 = 893 from by decide, show 8040/10 = 804 from by decide]
    exact comparison_8040
  · rw [show 8000+40*2 = 8080 from by decide]
    simp only [Row, show 8080+40 = 8120 from by decide, show 8080/2 = 4040 from by decide, show 8080/3 = 2693 from by decide, show 8080/4 = 2020 from by decide, show 8080/5 = 1616 from by decide, show 8080/6 = 1346 from by decide, show 8080/7 = 1154 from by decide, show 8080/8 = 1010 from by decide, show 8080/9 = 897 from by decide, show 8080/10 = 808 from by decide]
    exact comparison_8080
  · rw [show 8000+40*3 = 8120 from by decide]
    simp only [Row, show 8120+40 = 8160 from by decide, show 8120/2 = 4060 from by decide, show 8120/3 = 2706 from by decide, show 8120/4 = 2030 from by decide, show 8120/5 = 1624 from by decide, show 8120/6 = 1353 from by decide, show 8120/7 = 1160 from by decide, show 8120/8 = 1015 from by decide, show 8120/9 = 902 from by decide, show 8120/10 = 812 from by decide]
    exact comparison_8120
  · rw [show 8000+40*4 = 8160 from by decide]
    simp only [Row, show 8160+40 = 8200 from by decide, show 8160/2 = 4080 from by decide, show 8160/3 = 2720 from by decide, show 8160/4 = 2040 from by decide, show 8160/5 = 1632 from by decide, show 8160/6 = 1360 from by decide, show 8160/7 = 1165 from by decide, show 8160/8 = 1020 from by decide, show 8160/9 = 906 from by decide, show 8160/10 = 816 from by decide]
    exact comparison_8160
  · rw [show 8000+40*5 = 8200 from by decide]
    simp only [Row, show 8200+40 = 8240 from by decide, show 8200/2 = 4100 from by decide, show 8200/3 = 2733 from by decide, show 8200/4 = 2050 from by decide, show 8200/5 = 1640 from by decide, show 8200/6 = 1366 from by decide, show 8200/7 = 1171 from by decide, show 8200/8 = 1025 from by decide, show 8200/9 = 911 from by decide, show 8200/10 = 820 from by decide]
    exact comparison_8200
  · rw [show 8000+40*6 = 8240 from by decide]
    simp only [Row, show 8240+40 = 8280 from by decide, show 8240/2 = 4120 from by decide, show 8240/3 = 2746 from by decide, show 8240/4 = 2060 from by decide, show 8240/5 = 1648 from by decide, show 8240/6 = 1373 from by decide, show 8240/7 = 1177 from by decide, show 8240/8 = 1030 from by decide, show 8240/9 = 915 from by decide, show 8240/10 = 824 from by decide]
    exact comparison_8240
  · rw [show 8000+40*7 = 8280 from by decide]
    simp only [Row, show 8280+40 = 8320 from by decide, show 8280/2 = 4140 from by decide, show 8280/3 = 2760 from by decide, show 8280/4 = 2070 from by decide, show 8280/5 = 1656 from by decide, show 8280/6 = 1380 from by decide, show 8280/7 = 1182 from by decide, show 8280/8 = 1035 from by decide, show 8280/9 = 920 from by decide, show 8280/10 = 828 from by decide]
    exact comparison_8280
  · rw [show 8000+40*8 = 8320 from by decide]
    simp only [Row, show 8320+40 = 8360 from by decide, show 8320/2 = 4160 from by decide, show 8320/3 = 2773 from by decide, show 8320/4 = 2080 from by decide, show 8320/5 = 1664 from by decide, show 8320/6 = 1386 from by decide, show 8320/7 = 1188 from by decide, show 8320/8 = 1040 from by decide, show 8320/9 = 924 from by decide, show 8320/10 = 832 from by decide]
    exact comparison_8320
  · rw [show 8000+40*9 = 8360 from by decide]
    simp only [Row, show 8360+40 = 8400 from by decide, show 8360/2 = 4180 from by decide, show 8360/3 = 2786 from by decide, show 8360/4 = 2090 from by decide, show 8360/5 = 1672 from by decide, show 8360/6 = 1393 from by decide, show 8360/7 = 1194 from by decide, show 8360/8 = 1045 from by decide, show 8360/9 = 928 from by decide, show 8360/10 = 836 from by decide]
    exact comparison_8360
  · rw [show 8000+40*10 = 8400 from by decide]
    simp only [Row, show 8400+40 = 8440 from by decide, show 8400/2 = 4200 from by decide, show 8400/3 = 2800 from by decide, show 8400/4 = 2100 from by decide, show 8400/5 = 1680 from by decide, show 8400/6 = 1400 from by decide, show 8400/7 = 1200 from by decide, show 8400/8 = 1050 from by decide, show 8400/9 = 933 from by decide, show 8400/10 = 840 from by decide]
    exact comparison_8400
  · rw [show 8000+40*11 = 8440 from by decide]
    simp only [Row, show 8440+40 = 8480 from by decide, show 8440/2 = 4220 from by decide, show 8440/3 = 2813 from by decide, show 8440/4 = 2110 from by decide, show 8440/5 = 1688 from by decide, show 8440/6 = 1406 from by decide, show 8440/7 = 1205 from by decide, show 8440/8 = 1055 from by decide, show 8440/9 = 937 from by decide, show 8440/10 = 844 from by decide]
    exact comparison_8440
  · rw [show 8000+40*12 = 8480 from by decide]
    simp only [Row, show 8480+40 = 8520 from by decide, show 8480/2 = 4240 from by decide, show 8480/3 = 2826 from by decide, show 8480/4 = 2120 from by decide, show 8480/5 = 1696 from by decide, show 8480/6 = 1413 from by decide, show 8480/7 = 1211 from by decide, show 8480/8 = 1060 from by decide, show 8480/9 = 942 from by decide, show 8480/10 = 848 from by decide]
    exact comparison_8480
  · rw [show 8000+40*13 = 8520 from by decide]
    simp only [Row, show 8520+40 = 8560 from by decide, show 8520/2 = 4260 from by decide, show 8520/3 = 2840 from by decide, show 8520/4 = 2130 from by decide, show 8520/5 = 1704 from by decide, show 8520/6 = 1420 from by decide, show 8520/7 = 1217 from by decide, show 8520/8 = 1065 from by decide, show 8520/9 = 946 from by decide, show 8520/10 = 852 from by decide]
    exact comparison_8520
  · rw [show 8000+40*14 = 8560 from by decide]
    simp only [Row, show 8560+40 = 8600 from by decide, show 8560/2 = 4280 from by decide, show 8560/3 = 2853 from by decide, show 8560/4 = 2140 from by decide, show 8560/5 = 1712 from by decide, show 8560/6 = 1426 from by decide, show 8560/7 = 1222 from by decide, show 8560/8 = 1070 from by decide, show 8560/9 = 951 from by decide, show 8560/10 = 856 from by decide]
    exact comparison_8560
  · rw [show 8000+40*15 = 8600 from by decide]
    simp only [Row, show 8600+40 = 8640 from by decide, show 8600/2 = 4300 from by decide, show 8600/3 = 2866 from by decide, show 8600/4 = 2150 from by decide, show 8600/5 = 1720 from by decide, show 8600/6 = 1433 from by decide, show 8600/7 = 1228 from by decide, show 8600/8 = 1075 from by decide, show 8600/9 = 955 from by decide, show 8600/10 = 860 from by decide]
    exact comparison_8600
  · rw [show 8000+40*16 = 8640 from by decide]
    simp only [Row, show 8640+40 = 8680 from by decide, show 8640/2 = 4320 from by decide, show 8640/3 = 2880 from by decide, show 8640/4 = 2160 from by decide, show 8640/5 = 1728 from by decide, show 8640/6 = 1440 from by decide, show 8640/7 = 1234 from by decide, show 8640/8 = 1080 from by decide, show 8640/9 = 960 from by decide, show 8640/10 = 864 from by decide]
    exact comparison_8640
  · rw [show 8000+40*17 = 8680 from by decide]
    simp only [Row, show 8680+40 = 8720 from by decide, show 8680/2 = 4340 from by decide, show 8680/3 = 2893 from by decide, show 8680/4 = 2170 from by decide, show 8680/5 = 1736 from by decide, show 8680/6 = 1446 from by decide, show 8680/7 = 1240 from by decide, show 8680/8 = 1085 from by decide, show 8680/9 = 964 from by decide, show 8680/10 = 868 from by decide]
    exact comparison_8680
  · rw [show 8000+40*18 = 8720 from by decide]
    simp only [Row, show 8720+40 = 8760 from by decide, show 8720/2 = 4360 from by decide, show 8720/3 = 2906 from by decide, show 8720/4 = 2180 from by decide, show 8720/5 = 1744 from by decide, show 8720/6 = 1453 from by decide, show 8720/7 = 1245 from by decide, show 8720/8 = 1090 from by decide, show 8720/9 = 968 from by decide, show 8720/10 = 872 from by decide]
    exact comparison_8720
  · rw [show 8000+40*19 = 8760 from by decide]
    simp only [Row, show 8760+40 = 8800 from by decide, show 8760/2 = 4380 from by decide, show 8760/3 = 2920 from by decide, show 8760/4 = 2190 from by decide, show 8760/5 = 1752 from by decide, show 8760/6 = 1460 from by decide, show 8760/7 = 1251 from by decide, show 8760/8 = 1095 from by decide, show 8760/9 = 973 from by decide, show 8760/10 = 876 from by decide]
    exact comparison_8760
  · rw [show 8000+40*20 = 8800 from by decide]
    simp only [Row, show 8800+40 = 8840 from by decide, show 8800/2 = 4400 from by decide, show 8800/3 = 2933 from by decide, show 8800/4 = 2200 from by decide, show 8800/5 = 1760 from by decide, show 8800/6 = 1466 from by decide, show 8800/7 = 1257 from by decide, show 8800/8 = 1100 from by decide, show 8800/9 = 977 from by decide, show 8800/10 = 880 from by decide]
    exact comparison_8800
  · rw [show 8000+40*21 = 8840 from by decide]
    simp only [Row, show 8840+40 = 8880 from by decide, show 8840/2 = 4420 from by decide, show 8840/3 = 2946 from by decide, show 8840/4 = 2210 from by decide, show 8840/5 = 1768 from by decide, show 8840/6 = 1473 from by decide, show 8840/7 = 1262 from by decide, show 8840/8 = 1105 from by decide, show 8840/9 = 982 from by decide, show 8840/10 = 884 from by decide]
    exact comparison_8840
  · rw [show 8000+40*22 = 8880 from by decide]
    simp only [Row, show 8880+40 = 8920 from by decide, show 8880/2 = 4440 from by decide, show 8880/3 = 2960 from by decide, show 8880/4 = 2220 from by decide, show 8880/5 = 1776 from by decide, show 8880/6 = 1480 from by decide, show 8880/7 = 1268 from by decide, show 8880/8 = 1110 from by decide, show 8880/9 = 986 from by decide, show 8880/10 = 888 from by decide]
    exact comparison_8880
  · rw [show 8000+40*23 = 8920 from by decide]
    simp only [Row, show 8920+40 = 8960 from by decide, show 8920/2 = 4460 from by decide, show 8920/3 = 2973 from by decide, show 8920/4 = 2230 from by decide, show 8920/5 = 1784 from by decide, show 8920/6 = 1486 from by decide, show 8920/7 = 1274 from by decide, show 8920/8 = 1115 from by decide, show 8920/9 = 991 from by decide, show 8920/10 = 892 from by decide]
    exact comparison_8920
  · rw [show 8000+40*24 = 8960 from by decide]
    simp only [Row, show 8960+40 = 9000 from by decide, show 8960/2 = 4480 from by decide, show 8960/3 = 2986 from by decide, show 8960/4 = 2240 from by decide, show 8960/5 = 1792 from by decide, show 8960/6 = 1493 from by decide, show 8960/7 = 1280 from by decide, show 8960/8 = 1120 from by decide, show 8960/9 = 995 from by decide, show 8960/10 = 896 from by decide]
    exact comparison_8960
  · rw [show 8000+40*25 = 9000 from by decide]
    simp only [Row, show 9000+40 = 9040 from by decide, show 9000/2 = 4500 from by decide, show 9000/3 = 3000 from by decide, show 9000/4 = 2250 from by decide, show 9000/5 = 1800 from by decide, show 9000/6 = 1500 from by decide, show 9000/7 = 1285 from by decide, show 9000/8 = 1125 from by decide, show 9000/9 = 1000 from by decide, show 9000/10 = 900 from by decide]
    exact comparison_9000
  · rw [show 8000+40*26 = 9040 from by decide]
    simp only [Row, show 9040+40 = 9080 from by decide, show 9040/2 = 4520 from by decide, show 9040/3 = 3013 from by decide, show 9040/4 = 2260 from by decide, show 9040/5 = 1808 from by decide, show 9040/6 = 1506 from by decide, show 9040/7 = 1291 from by decide, show 9040/8 = 1130 from by decide, show 9040/9 = 1004 from by decide, show 9040/10 = 904 from by decide]
    exact comparison_9040
  · rw [show 8000+40*27 = 9080 from by decide]
    simp only [Row, show 9080+40 = 9120 from by decide, show 9080/2 = 4540 from by decide, show 9080/3 = 3026 from by decide, show 9080/4 = 2270 from by decide, show 9080/5 = 1816 from by decide, show 9080/6 = 1513 from by decide, show 9080/7 = 1297 from by decide, show 9080/8 = 1135 from by decide, show 9080/9 = 1008 from by decide, show 9080/10 = 908 from by decide]
    exact comparison_9080
  · rw [show 8000+40*28 = 9120 from by decide]
    simp only [Row, show 9120+40 = 9160 from by decide, show 9120/2 = 4560 from by decide, show 9120/3 = 3040 from by decide, show 9120/4 = 2280 from by decide, show 9120/5 = 1824 from by decide, show 9120/6 = 1520 from by decide, show 9120/7 = 1302 from by decide, show 9120/8 = 1140 from by decide, show 9120/9 = 1013 from by decide, show 9120/10 = 912 from by decide]
    exact comparison_9120
  · rw [show 8000+40*29 = 9160 from by decide]
    simp only [Row, show 9160+40 = 9200 from by decide, show 9160/2 = 4580 from by decide, show 9160/3 = 3053 from by decide, show 9160/4 = 2290 from by decide, show 9160/5 = 1832 from by decide, show 9160/6 = 1526 from by decide, show 9160/7 = 1308 from by decide, show 9160/8 = 1145 from by decide, show 9160/9 = 1017 from by decide, show 9160/10 = 916 from by decide]
    exact comparison_9160
  · rw [show 8000+40*30 = 9200 from by decide]
    simp only [Row, show 9200+40 = 9240 from by decide, show 9200/2 = 4600 from by decide, show 9200/3 = 3066 from by decide, show 9200/4 = 2300 from by decide, show 9200/5 = 1840 from by decide, show 9200/6 = 1533 from by decide, show 9200/7 = 1314 from by decide, show 9200/8 = 1150 from by decide, show 9200/9 = 1022 from by decide, show 9200/10 = 920 from by decide]
    exact comparison_9200
  · rw [show 8000+40*31 = 9240 from by decide]
    simp only [Row, show 9240+40 = 9280 from by decide, show 9240/2 = 4620 from by decide, show 9240/3 = 3080 from by decide, show 9240/4 = 2310 from by decide, show 9240/5 = 1848 from by decide, show 9240/6 = 1540 from by decide, show 9240/7 = 1320 from by decide, show 9240/8 = 1155 from by decide, show 9240/9 = 1026 from by decide, show 9240/10 = 924 from by decide]
    exact comparison_9240
  · rw [show 8000+40*32 = 9280 from by decide]
    simp only [Row, show 9280+40 = 9320 from by decide, show 9280/2 = 4640 from by decide, show 9280/3 = 3093 from by decide, show 9280/4 = 2320 from by decide, show 9280/5 = 1856 from by decide, show 9280/6 = 1546 from by decide, show 9280/7 = 1325 from by decide, show 9280/8 = 1160 from by decide, show 9280/9 = 1031 from by decide, show 9280/10 = 928 from by decide]
    exact comparison_9280
  · rw [show 8000+40*33 = 9320 from by decide]
    simp only [Row, show 9320+40 = 9360 from by decide, show 9320/2 = 4660 from by decide, show 9320/3 = 3106 from by decide, show 9320/4 = 2330 from by decide, show 9320/5 = 1864 from by decide, show 9320/6 = 1553 from by decide, show 9320/7 = 1331 from by decide, show 9320/8 = 1165 from by decide, show 9320/9 = 1035 from by decide, show 9320/10 = 932 from by decide]
    exact comparison_9320
  · rw [show 8000+40*34 = 9360 from by decide]
    simp only [Row, show 9360+40 = 9400 from by decide, show 9360/2 = 4680 from by decide, show 9360/3 = 3120 from by decide, show 9360/4 = 2340 from by decide, show 9360/5 = 1872 from by decide, show 9360/6 = 1560 from by decide, show 9360/7 = 1337 from by decide, show 9360/8 = 1170 from by decide, show 9360/9 = 1040 from by decide, show 9360/10 = 936 from by decide]
    exact comparison_9360
  · rw [show 8000+40*35 = 9400 from by decide]
    simp only [Row, show 9400+40 = 9440 from by decide, show 9400/2 = 4700 from by decide, show 9400/3 = 3133 from by decide, show 9400/4 = 2350 from by decide, show 9400/5 = 1880 from by decide, show 9400/6 = 1566 from by decide, show 9400/7 = 1342 from by decide, show 9400/8 = 1175 from by decide, show 9400/9 = 1044 from by decide, show 9400/10 = 940 from by decide]
    exact comparison_9400
  · rw [show 8000+40*36 = 9440 from by decide]
    simp only [Row, show 9440+40 = 9480 from by decide, show 9440/2 = 4720 from by decide, show 9440/3 = 3146 from by decide, show 9440/4 = 2360 from by decide, show 9440/5 = 1888 from by decide, show 9440/6 = 1573 from by decide, show 9440/7 = 1348 from by decide, show 9440/8 = 1180 from by decide, show 9440/9 = 1048 from by decide, show 9440/10 = 944 from by decide]
    exact comparison_9440
  · rw [show 8000+40*37 = 9480 from by decide]
    simp only [Row, show 9480+40 = 9520 from by decide, show 9480/2 = 4740 from by decide, show 9480/3 = 3160 from by decide, show 9480/4 = 2370 from by decide, show 9480/5 = 1896 from by decide, show 9480/6 = 1580 from by decide, show 9480/7 = 1354 from by decide, show 9480/8 = 1185 from by decide, show 9480/9 = 1053 from by decide, show 9480/10 = 948 from by decide]
    exact comparison_9480
  · rw [show 8000+40*38 = 9520 from by decide]
    simp only [Row, show 9520+40 = 9560 from by decide, show 9520/2 = 4760 from by decide, show 9520/3 = 3173 from by decide, show 9520/4 = 2380 from by decide, show 9520/5 = 1904 from by decide, show 9520/6 = 1586 from by decide, show 9520/7 = 1360 from by decide, show 9520/8 = 1190 from by decide, show 9520/9 = 1057 from by decide, show 9520/10 = 952 from by decide]
    exact comparison_9520
  · rw [show 8000+40*39 = 9560 from by decide]
    simp only [Row, show 9560+40 = 9600 from by decide, show 9560/2 = 4780 from by decide, show 9560/3 = 3186 from by decide, show 9560/4 = 2390 from by decide, show 9560/5 = 1912 from by decide, show 9560/6 = 1593 from by decide, show 9560/7 = 1365 from by decide, show 9560/8 = 1195 from by decide, show 9560/9 = 1062 from by decide, show 9560/10 = 956 from by decide]
    exact comparison_9560
  · rw [show 8000+40*40 = 9600 from by decide]
    simp only [Row, show 9600+40 = 9640 from by decide, show 9600/2 = 4800 from by decide, show 9600/3 = 3200 from by decide, show 9600/4 = 2400 from by decide, show 9600/5 = 1920 from by decide, show 9600/6 = 1600 from by decide, show 9600/7 = 1371 from by decide, show 9600/8 = 1200 from by decide, show 9600/9 = 1066 from by decide, show 9600/10 = 960 from by decide]
    exact comparison_9600
  · rw [show 8000+40*41 = 9640 from by decide]
    simp only [Row, show 9640+40 = 9680 from by decide, show 9640/2 = 4820 from by decide, show 9640/3 = 3213 from by decide, show 9640/4 = 2410 from by decide, show 9640/5 = 1928 from by decide, show 9640/6 = 1606 from by decide, show 9640/7 = 1377 from by decide, show 9640/8 = 1205 from by decide, show 9640/9 = 1071 from by decide, show 9640/10 = 964 from by decide]
    exact comparison_9640
  · rw [show 8000+40*42 = 9680 from by decide]
    simp only [Row, show 9680+40 = 9720 from by decide, show 9680/2 = 4840 from by decide, show 9680/3 = 3226 from by decide, show 9680/4 = 2420 from by decide, show 9680/5 = 1936 from by decide, show 9680/6 = 1613 from by decide, show 9680/7 = 1382 from by decide, show 9680/8 = 1210 from by decide, show 9680/9 = 1075 from by decide, show 9680/10 = 968 from by decide]
    exact comparison_9680
  · rw [show 8000+40*43 = 9720 from by decide]
    simp only [Row, show 9720+40 = 9760 from by decide, show 9720/2 = 4860 from by decide, show 9720/3 = 3240 from by decide, show 9720/4 = 2430 from by decide, show 9720/5 = 1944 from by decide, show 9720/6 = 1620 from by decide, show 9720/7 = 1388 from by decide, show 9720/8 = 1215 from by decide, show 9720/9 = 1080 from by decide, show 9720/10 = 972 from by decide]
    exact comparison_9720
  · rw [show 8000+40*44 = 9760 from by decide]
    simp only [Row, show 9760+40 = 9800 from by decide, show 9760/2 = 4880 from by decide, show 9760/3 = 3253 from by decide, show 9760/4 = 2440 from by decide, show 9760/5 = 1952 from by decide, show 9760/6 = 1626 from by decide, show 9760/7 = 1394 from by decide, show 9760/8 = 1220 from by decide, show 9760/9 = 1084 from by decide, show 9760/10 = 976 from by decide]
    exact comparison_9760
  · rw [show 8000+40*45 = 9800 from by decide]
    simp only [Row, show 9800+40 = 9840 from by decide, show 9800/2 = 4900 from by decide, show 9800/3 = 3266 from by decide, show 9800/4 = 2450 from by decide, show 9800/5 = 1960 from by decide, show 9800/6 = 1633 from by decide, show 9800/7 = 1400 from by decide, show 9800/8 = 1225 from by decide, show 9800/9 = 1088 from by decide, show 9800/10 = 980 from by decide]
    exact comparison_9800
  · rw [show 8000+40*46 = 9840 from by decide]
    simp only [Row, show 9840+40 = 9880 from by decide, show 9840/2 = 4920 from by decide, show 9840/3 = 3280 from by decide, show 9840/4 = 2460 from by decide, show 9840/5 = 1968 from by decide, show 9840/6 = 1640 from by decide, show 9840/7 = 1405 from by decide, show 9840/8 = 1230 from by decide, show 9840/9 = 1093 from by decide, show 9840/10 = 984 from by decide]
    exact comparison_9840
  · rw [show 8000+40*47 = 9880 from by decide]
    simp only [Row, show 9880+40 = 9920 from by decide, show 9880/2 = 4940 from by decide, show 9880/3 = 3293 from by decide, show 9880/4 = 2470 from by decide, show 9880/5 = 1976 from by decide, show 9880/6 = 1646 from by decide, show 9880/7 = 1411 from by decide, show 9880/8 = 1235 from by decide, show 9880/9 = 1097 from by decide, show 9880/10 = 988 from by decide]
    exact comparison_9880
  · rw [show 8000+40*48 = 9920 from by decide]
    simp only [Row, show 9920+40 = 9960 from by decide, show 9920/2 = 4960 from by decide, show 9920/3 = 3306 from by decide, show 9920/4 = 2480 from by decide, show 9920/5 = 1984 from by decide, show 9920/6 = 1653 from by decide, show 9920/7 = 1417 from by decide, show 9920/8 = 1240 from by decide, show 9920/9 = 1102 from by decide, show 9920/10 = 992 from by decide]
    exact comparison_9920
  · rw [show 8000+40*49 = 9960 from by decide]
    simp only [Row, show 9960+40 = 10000 from by decide, show 9960/2 = 4980 from by decide, show 9960/3 = 3320 from by decide, show 9960/4 = 2490 from by decide, show 9960/5 = 1992 from by decide, show 9960/6 = 1660 from by decide, show 9960/7 = 1422 from by decide, show 9960/8 = 1245 from by decide, show 9960/9 = 1106 from by decide, show 9960/10 = 996 from by decide]
    exact comparison_9960

private theorem rowGroup_50 (k : ℕ) (h1 : 50 ≤ k) (h2 : k < 100) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*50 = 10000 from by decide]
    simp only [Row, show 10000+40 = 10040 from by decide, show 10000/2 = 5000 from by decide, show 10000/3 = 3333 from by decide, show 10000/4 = 2500 from by decide, show 10000/5 = 2000 from by decide, show 10000/6 = 1666 from by decide, show 10000/7 = 1428 from by decide, show 10000/8 = 1250 from by decide, show 10000/9 = 1111 from by decide, show 10000/10 = 1000 from by decide]
    exact comparison_10000
  · rw [show 8000+40*51 = 10040 from by decide]
    simp only [Row, show 10040+40 = 10080 from by decide, show 10040/2 = 5020 from by decide, show 10040/3 = 3346 from by decide, show 10040/4 = 2510 from by decide, show 10040/5 = 2008 from by decide, show 10040/6 = 1673 from by decide, show 10040/7 = 1434 from by decide, show 10040/8 = 1255 from by decide, show 10040/9 = 1115 from by decide, show 10040/10 = 1004 from by decide]
    exact comparison_10040
  · rw [show 8000+40*52 = 10080 from by decide]
    simp only [Row, show 10080+40 = 10120 from by decide, show 10080/2 = 5040 from by decide, show 10080/3 = 3360 from by decide, show 10080/4 = 2520 from by decide, show 10080/5 = 2016 from by decide, show 10080/6 = 1680 from by decide, show 10080/7 = 1440 from by decide, show 10080/8 = 1260 from by decide, show 10080/9 = 1120 from by decide, show 10080/10 = 1008 from by decide]
    exact comparison_10080
  · rw [show 8000+40*53 = 10120 from by decide]
    simp only [Row, show 10120+40 = 10160 from by decide, show 10120/2 = 5060 from by decide, show 10120/3 = 3373 from by decide, show 10120/4 = 2530 from by decide, show 10120/5 = 2024 from by decide, show 10120/6 = 1686 from by decide, show 10120/7 = 1445 from by decide, show 10120/8 = 1265 from by decide, show 10120/9 = 1124 from by decide, show 10120/10 = 1012 from by decide]
    exact comparison_10120
  · rw [show 8000+40*54 = 10160 from by decide]
    simp only [Row, show 10160+40 = 10200 from by decide, show 10160/2 = 5080 from by decide, show 10160/3 = 3386 from by decide, show 10160/4 = 2540 from by decide, show 10160/5 = 2032 from by decide, show 10160/6 = 1693 from by decide, show 10160/7 = 1451 from by decide, show 10160/8 = 1270 from by decide, show 10160/9 = 1128 from by decide, show 10160/10 = 1016 from by decide]
    exact comparison_10160
  · rw [show 8000+40*55 = 10200 from by decide]
    simp only [Row, show 10200+40 = 10240 from by decide, show 10200/2 = 5100 from by decide, show 10200/3 = 3400 from by decide, show 10200/4 = 2550 from by decide, show 10200/5 = 2040 from by decide, show 10200/6 = 1700 from by decide, show 10200/7 = 1457 from by decide, show 10200/8 = 1275 from by decide, show 10200/9 = 1133 from by decide, show 10200/10 = 1020 from by decide]
    exact comparison_10200
  · rw [show 8000+40*56 = 10240 from by decide]
    simp only [Row, show 10240+40 = 10280 from by decide, show 10240/2 = 5120 from by decide, show 10240/3 = 3413 from by decide, show 10240/4 = 2560 from by decide, show 10240/5 = 2048 from by decide, show 10240/6 = 1706 from by decide, show 10240/7 = 1462 from by decide, show 10240/8 = 1280 from by decide, show 10240/9 = 1137 from by decide, show 10240/10 = 1024 from by decide]
    exact comparison_10240
  · rw [show 8000+40*57 = 10280 from by decide]
    simp only [Row, show 10280+40 = 10320 from by decide, show 10280/2 = 5140 from by decide, show 10280/3 = 3426 from by decide, show 10280/4 = 2570 from by decide, show 10280/5 = 2056 from by decide, show 10280/6 = 1713 from by decide, show 10280/7 = 1468 from by decide, show 10280/8 = 1285 from by decide, show 10280/9 = 1142 from by decide, show 10280/10 = 1028 from by decide]
    exact comparison_10280
  · rw [show 8000+40*58 = 10320 from by decide]
    simp only [Row, show 10320+40 = 10360 from by decide, show 10320/2 = 5160 from by decide, show 10320/3 = 3440 from by decide, show 10320/4 = 2580 from by decide, show 10320/5 = 2064 from by decide, show 10320/6 = 1720 from by decide, show 10320/7 = 1474 from by decide, show 10320/8 = 1290 from by decide, show 10320/9 = 1146 from by decide, show 10320/10 = 1032 from by decide]
    exact comparison_10320
  · rw [show 8000+40*59 = 10360 from by decide]
    simp only [Row, show 10360+40 = 10400 from by decide, show 10360/2 = 5180 from by decide, show 10360/3 = 3453 from by decide, show 10360/4 = 2590 from by decide, show 10360/5 = 2072 from by decide, show 10360/6 = 1726 from by decide, show 10360/7 = 1480 from by decide, show 10360/8 = 1295 from by decide, show 10360/9 = 1151 from by decide, show 10360/10 = 1036 from by decide]
    exact comparison_10360
  · rw [show 8000+40*60 = 10400 from by decide]
    simp only [Row, show 10400+40 = 10440 from by decide, show 10400/2 = 5200 from by decide, show 10400/3 = 3466 from by decide, show 10400/4 = 2600 from by decide, show 10400/5 = 2080 from by decide, show 10400/6 = 1733 from by decide, show 10400/7 = 1485 from by decide, show 10400/8 = 1300 from by decide, show 10400/9 = 1155 from by decide, show 10400/10 = 1040 from by decide]
    exact comparison_10400
  · rw [show 8000+40*61 = 10440 from by decide]
    simp only [Row, show 10440+40 = 10480 from by decide, show 10440/2 = 5220 from by decide, show 10440/3 = 3480 from by decide, show 10440/4 = 2610 from by decide, show 10440/5 = 2088 from by decide, show 10440/6 = 1740 from by decide, show 10440/7 = 1491 from by decide, show 10440/8 = 1305 from by decide, show 10440/9 = 1160 from by decide, show 10440/10 = 1044 from by decide]
    exact comparison_10440
  · rw [show 8000+40*62 = 10480 from by decide]
    simp only [Row, show 10480+40 = 10520 from by decide, show 10480/2 = 5240 from by decide, show 10480/3 = 3493 from by decide, show 10480/4 = 2620 from by decide, show 10480/5 = 2096 from by decide, show 10480/6 = 1746 from by decide, show 10480/7 = 1497 from by decide, show 10480/8 = 1310 from by decide, show 10480/9 = 1164 from by decide, show 10480/10 = 1048 from by decide]
    exact comparison_10480
  · rw [show 8000+40*63 = 10520 from by decide]
    simp only [Row, show 10520+40 = 10560 from by decide, show 10520/2 = 5260 from by decide, show 10520/3 = 3506 from by decide, show 10520/4 = 2630 from by decide, show 10520/5 = 2104 from by decide, show 10520/6 = 1753 from by decide, show 10520/7 = 1502 from by decide, show 10520/8 = 1315 from by decide, show 10520/9 = 1168 from by decide, show 10520/10 = 1052 from by decide]
    exact comparison_10520
  · rw [show 8000+40*64 = 10560 from by decide]
    simp only [Row, show 10560+40 = 10600 from by decide, show 10560/2 = 5280 from by decide, show 10560/3 = 3520 from by decide, show 10560/4 = 2640 from by decide, show 10560/5 = 2112 from by decide, show 10560/6 = 1760 from by decide, show 10560/7 = 1508 from by decide, show 10560/8 = 1320 from by decide, show 10560/9 = 1173 from by decide, show 10560/10 = 1056 from by decide]
    exact comparison_10560
  · rw [show 8000+40*65 = 10600 from by decide]
    simp only [Row, show 10600+40 = 10640 from by decide, show 10600/2 = 5300 from by decide, show 10600/3 = 3533 from by decide, show 10600/4 = 2650 from by decide, show 10600/5 = 2120 from by decide, show 10600/6 = 1766 from by decide, show 10600/7 = 1514 from by decide, show 10600/8 = 1325 from by decide, show 10600/9 = 1177 from by decide, show 10600/10 = 1060 from by decide]
    exact comparison_10600
  · rw [show 8000+40*66 = 10640 from by decide]
    simp only [Row, show 10640+40 = 10680 from by decide, show 10640/2 = 5320 from by decide, show 10640/3 = 3546 from by decide, show 10640/4 = 2660 from by decide, show 10640/5 = 2128 from by decide, show 10640/6 = 1773 from by decide, show 10640/7 = 1520 from by decide, show 10640/8 = 1330 from by decide, show 10640/9 = 1182 from by decide, show 10640/10 = 1064 from by decide]
    exact comparison_10640
  · rw [show 8000+40*67 = 10680 from by decide]
    simp only [Row, show 10680+40 = 10720 from by decide, show 10680/2 = 5340 from by decide, show 10680/3 = 3560 from by decide, show 10680/4 = 2670 from by decide, show 10680/5 = 2136 from by decide, show 10680/6 = 1780 from by decide, show 10680/7 = 1525 from by decide, show 10680/8 = 1335 from by decide, show 10680/9 = 1186 from by decide, show 10680/10 = 1068 from by decide]
    exact comparison_10680
  · rw [show 8000+40*68 = 10720 from by decide]
    simp only [Row, show 10720+40 = 10760 from by decide, show 10720/2 = 5360 from by decide, show 10720/3 = 3573 from by decide, show 10720/4 = 2680 from by decide, show 10720/5 = 2144 from by decide, show 10720/6 = 1786 from by decide, show 10720/7 = 1531 from by decide, show 10720/8 = 1340 from by decide, show 10720/9 = 1191 from by decide, show 10720/10 = 1072 from by decide]
    exact comparison_10720
  · rw [show 8000+40*69 = 10760 from by decide]
    simp only [Row, show 10760+40 = 10800 from by decide, show 10760/2 = 5380 from by decide, show 10760/3 = 3586 from by decide, show 10760/4 = 2690 from by decide, show 10760/5 = 2152 from by decide, show 10760/6 = 1793 from by decide, show 10760/7 = 1537 from by decide, show 10760/8 = 1345 from by decide, show 10760/9 = 1195 from by decide, show 10760/10 = 1076 from by decide]
    exact comparison_10760
  · rw [show 8000+40*70 = 10800 from by decide]
    simp only [Row, show 10800+40 = 10840 from by decide, show 10800/2 = 5400 from by decide, show 10800/3 = 3600 from by decide, show 10800/4 = 2700 from by decide, show 10800/5 = 2160 from by decide, show 10800/6 = 1800 from by decide, show 10800/7 = 1542 from by decide, show 10800/8 = 1350 from by decide, show 10800/9 = 1200 from by decide, show 10800/10 = 1080 from by decide]
    exact comparison_10800
  · rw [show 8000+40*71 = 10840 from by decide]
    simp only [Row, show 10840+40 = 10880 from by decide, show 10840/2 = 5420 from by decide, show 10840/3 = 3613 from by decide, show 10840/4 = 2710 from by decide, show 10840/5 = 2168 from by decide, show 10840/6 = 1806 from by decide, show 10840/7 = 1548 from by decide, show 10840/8 = 1355 from by decide, show 10840/9 = 1204 from by decide, show 10840/10 = 1084 from by decide]
    exact comparison_10840
  · rw [show 8000+40*72 = 10880 from by decide]
    simp only [Row, show 10880+40 = 10920 from by decide, show 10880/2 = 5440 from by decide, show 10880/3 = 3626 from by decide, show 10880/4 = 2720 from by decide, show 10880/5 = 2176 from by decide, show 10880/6 = 1813 from by decide, show 10880/7 = 1554 from by decide, show 10880/8 = 1360 from by decide, show 10880/9 = 1208 from by decide, show 10880/10 = 1088 from by decide]
    exact comparison_10880
  · rw [show 8000+40*73 = 10920 from by decide]
    simp only [Row, show 10920+40 = 10960 from by decide, show 10920/2 = 5460 from by decide, show 10920/3 = 3640 from by decide, show 10920/4 = 2730 from by decide, show 10920/5 = 2184 from by decide, show 10920/6 = 1820 from by decide, show 10920/7 = 1560 from by decide, show 10920/8 = 1365 from by decide, show 10920/9 = 1213 from by decide, show 10920/10 = 1092 from by decide]
    exact comparison_10920
  · rw [show 8000+40*74 = 10960 from by decide]
    simp only [Row, show 10960+40 = 11000 from by decide, show 10960/2 = 5480 from by decide, show 10960/3 = 3653 from by decide, show 10960/4 = 2740 from by decide, show 10960/5 = 2192 from by decide, show 10960/6 = 1826 from by decide, show 10960/7 = 1565 from by decide, show 10960/8 = 1370 from by decide, show 10960/9 = 1217 from by decide, show 10960/10 = 1096 from by decide]
    exact comparison_10960
  · rw [show 8000+40*75 = 11000 from by decide]
    simp only [Row, show 11000+40 = 11040 from by decide, show 11000/2 = 5500 from by decide, show 11000/3 = 3666 from by decide, show 11000/4 = 2750 from by decide, show 11000/5 = 2200 from by decide, show 11000/6 = 1833 from by decide, show 11000/7 = 1571 from by decide, show 11000/8 = 1375 from by decide, show 11000/9 = 1222 from by decide, show 11000/10 = 1100 from by decide]
    exact comparison_11000
  · rw [show 8000+40*76 = 11040 from by decide]
    simp only [Row, show 11040+40 = 11080 from by decide, show 11040/2 = 5520 from by decide, show 11040/3 = 3680 from by decide, show 11040/4 = 2760 from by decide, show 11040/5 = 2208 from by decide, show 11040/6 = 1840 from by decide, show 11040/7 = 1577 from by decide, show 11040/8 = 1380 from by decide, show 11040/9 = 1226 from by decide, show 11040/10 = 1104 from by decide]
    exact comparison_11040
  · rw [show 8000+40*77 = 11080 from by decide]
    simp only [Row, show 11080+40 = 11120 from by decide, show 11080/2 = 5540 from by decide, show 11080/3 = 3693 from by decide, show 11080/4 = 2770 from by decide, show 11080/5 = 2216 from by decide, show 11080/6 = 1846 from by decide, show 11080/7 = 1582 from by decide, show 11080/8 = 1385 from by decide, show 11080/9 = 1231 from by decide, show 11080/10 = 1108 from by decide]
    exact comparison_11080
  · rw [show 8000+40*78 = 11120 from by decide]
    simp only [Row, show 11120+40 = 11160 from by decide, show 11120/2 = 5560 from by decide, show 11120/3 = 3706 from by decide, show 11120/4 = 2780 from by decide, show 11120/5 = 2224 from by decide, show 11120/6 = 1853 from by decide, show 11120/7 = 1588 from by decide, show 11120/8 = 1390 from by decide, show 11120/9 = 1235 from by decide, show 11120/10 = 1112 from by decide]
    exact comparison_11120
  · rw [show 8000+40*79 = 11160 from by decide]
    simp only [Row, show 11160+40 = 11200 from by decide, show 11160/2 = 5580 from by decide, show 11160/3 = 3720 from by decide, show 11160/4 = 2790 from by decide, show 11160/5 = 2232 from by decide, show 11160/6 = 1860 from by decide, show 11160/7 = 1594 from by decide, show 11160/8 = 1395 from by decide, show 11160/9 = 1240 from by decide, show 11160/10 = 1116 from by decide]
    exact comparison_11160
  · rw [show 8000+40*80 = 11200 from by decide]
    simp only [Row, show 11200+40 = 11240 from by decide, show 11200/2 = 5600 from by decide, show 11200/3 = 3733 from by decide, show 11200/4 = 2800 from by decide, show 11200/5 = 2240 from by decide, show 11200/6 = 1866 from by decide, show 11200/7 = 1600 from by decide, show 11200/8 = 1400 from by decide, show 11200/9 = 1244 from by decide, show 11200/10 = 1120 from by decide]
    exact comparison_11200
  · rw [show 8000+40*81 = 11240 from by decide]
    simp only [Row, show 11240+40 = 11280 from by decide, show 11240/2 = 5620 from by decide, show 11240/3 = 3746 from by decide, show 11240/4 = 2810 from by decide, show 11240/5 = 2248 from by decide, show 11240/6 = 1873 from by decide, show 11240/7 = 1605 from by decide, show 11240/8 = 1405 from by decide, show 11240/9 = 1248 from by decide, show 11240/10 = 1124 from by decide]
    exact comparison_11240
  · rw [show 8000+40*82 = 11280 from by decide]
    simp only [Row, show 11280+40 = 11320 from by decide, show 11280/2 = 5640 from by decide, show 11280/3 = 3760 from by decide, show 11280/4 = 2820 from by decide, show 11280/5 = 2256 from by decide, show 11280/6 = 1880 from by decide, show 11280/7 = 1611 from by decide, show 11280/8 = 1410 from by decide, show 11280/9 = 1253 from by decide, show 11280/10 = 1128 from by decide]
    exact comparison_11280
  · rw [show 8000+40*83 = 11320 from by decide]
    simp only [Row, show 11320+40 = 11360 from by decide, show 11320/2 = 5660 from by decide, show 11320/3 = 3773 from by decide, show 11320/4 = 2830 from by decide, show 11320/5 = 2264 from by decide, show 11320/6 = 1886 from by decide, show 11320/7 = 1617 from by decide, show 11320/8 = 1415 from by decide, show 11320/9 = 1257 from by decide, show 11320/10 = 1132 from by decide]
    exact comparison_11320
  · rw [show 8000+40*84 = 11360 from by decide]
    simp only [Row, show 11360+40 = 11400 from by decide, show 11360/2 = 5680 from by decide, show 11360/3 = 3786 from by decide, show 11360/4 = 2840 from by decide, show 11360/5 = 2272 from by decide, show 11360/6 = 1893 from by decide, show 11360/7 = 1622 from by decide, show 11360/8 = 1420 from by decide, show 11360/9 = 1262 from by decide, show 11360/10 = 1136 from by decide]
    exact comparison_11360
  · rw [show 8000+40*85 = 11400 from by decide]
    simp only [Row, show 11400+40 = 11440 from by decide, show 11400/2 = 5700 from by decide, show 11400/3 = 3800 from by decide, show 11400/4 = 2850 from by decide, show 11400/5 = 2280 from by decide, show 11400/6 = 1900 from by decide, show 11400/7 = 1628 from by decide, show 11400/8 = 1425 from by decide, show 11400/9 = 1266 from by decide, show 11400/10 = 1140 from by decide]
    exact comparison_11400
  · rw [show 8000+40*86 = 11440 from by decide]
    simp only [Row, show 11440+40 = 11480 from by decide, show 11440/2 = 5720 from by decide, show 11440/3 = 3813 from by decide, show 11440/4 = 2860 from by decide, show 11440/5 = 2288 from by decide, show 11440/6 = 1906 from by decide, show 11440/7 = 1634 from by decide, show 11440/8 = 1430 from by decide, show 11440/9 = 1271 from by decide, show 11440/10 = 1144 from by decide]
    exact comparison_11440
  · rw [show 8000+40*87 = 11480 from by decide]
    simp only [Row, show 11480+40 = 11520 from by decide, show 11480/2 = 5740 from by decide, show 11480/3 = 3826 from by decide, show 11480/4 = 2870 from by decide, show 11480/5 = 2296 from by decide, show 11480/6 = 1913 from by decide, show 11480/7 = 1640 from by decide, show 11480/8 = 1435 from by decide, show 11480/9 = 1275 from by decide, show 11480/10 = 1148 from by decide]
    exact comparison_11480
  · rw [show 8000+40*88 = 11520 from by decide]
    simp only [Row, show 11520+40 = 11560 from by decide, show 11520/2 = 5760 from by decide, show 11520/3 = 3840 from by decide, show 11520/4 = 2880 from by decide, show 11520/5 = 2304 from by decide, show 11520/6 = 1920 from by decide, show 11520/7 = 1645 from by decide, show 11520/8 = 1440 from by decide, show 11520/9 = 1280 from by decide, show 11520/10 = 1152 from by decide]
    exact comparison_11520
  · rw [show 8000+40*89 = 11560 from by decide]
    simp only [Row, show 11560+40 = 11600 from by decide, show 11560/2 = 5780 from by decide, show 11560/3 = 3853 from by decide, show 11560/4 = 2890 from by decide, show 11560/5 = 2312 from by decide, show 11560/6 = 1926 from by decide, show 11560/7 = 1651 from by decide, show 11560/8 = 1445 from by decide, show 11560/9 = 1284 from by decide, show 11560/10 = 1156 from by decide]
    exact comparison_11560
  · rw [show 8000+40*90 = 11600 from by decide]
    simp only [Row, show 11600+40 = 11640 from by decide, show 11600/2 = 5800 from by decide, show 11600/3 = 3866 from by decide, show 11600/4 = 2900 from by decide, show 11600/5 = 2320 from by decide, show 11600/6 = 1933 from by decide, show 11600/7 = 1657 from by decide, show 11600/8 = 1450 from by decide, show 11600/9 = 1288 from by decide, show 11600/10 = 1160 from by decide]
    exact comparison_11600
  · rw [show 8000+40*91 = 11640 from by decide]
    simp only [Row, show 11640+40 = 11680 from by decide, show 11640/2 = 5820 from by decide, show 11640/3 = 3880 from by decide, show 11640/4 = 2910 from by decide, show 11640/5 = 2328 from by decide, show 11640/6 = 1940 from by decide, show 11640/7 = 1662 from by decide, show 11640/8 = 1455 from by decide, show 11640/9 = 1293 from by decide, show 11640/10 = 1164 from by decide]
    exact comparison_11640
  · rw [show 8000+40*92 = 11680 from by decide]
    simp only [Row, show 11680+40 = 11720 from by decide, show 11680/2 = 5840 from by decide, show 11680/3 = 3893 from by decide, show 11680/4 = 2920 from by decide, show 11680/5 = 2336 from by decide, show 11680/6 = 1946 from by decide, show 11680/7 = 1668 from by decide, show 11680/8 = 1460 from by decide, show 11680/9 = 1297 from by decide, show 11680/10 = 1168 from by decide]
    exact comparison_11680
  · rw [show 8000+40*93 = 11720 from by decide]
    simp only [Row, show 11720+40 = 11760 from by decide, show 11720/2 = 5860 from by decide, show 11720/3 = 3906 from by decide, show 11720/4 = 2930 from by decide, show 11720/5 = 2344 from by decide, show 11720/6 = 1953 from by decide, show 11720/7 = 1674 from by decide, show 11720/8 = 1465 from by decide, show 11720/9 = 1302 from by decide, show 11720/10 = 1172 from by decide]
    exact comparison_11720
  · rw [show 8000+40*94 = 11760 from by decide]
    simp only [Row, show 11760+40 = 11800 from by decide, show 11760/2 = 5880 from by decide, show 11760/3 = 3920 from by decide, show 11760/4 = 2940 from by decide, show 11760/5 = 2352 from by decide, show 11760/6 = 1960 from by decide, show 11760/7 = 1680 from by decide, show 11760/8 = 1470 from by decide, show 11760/9 = 1306 from by decide, show 11760/10 = 1176 from by decide]
    exact comparison_11760
  · rw [show 8000+40*95 = 11800 from by decide]
    simp only [Row, show 11800+40 = 11840 from by decide, show 11800/2 = 5900 from by decide, show 11800/3 = 3933 from by decide, show 11800/4 = 2950 from by decide, show 11800/5 = 2360 from by decide, show 11800/6 = 1966 from by decide, show 11800/7 = 1685 from by decide, show 11800/8 = 1475 from by decide, show 11800/9 = 1311 from by decide, show 11800/10 = 1180 from by decide]
    exact comparison_11800
  · rw [show 8000+40*96 = 11840 from by decide]
    simp only [Row, show 11840+40 = 11880 from by decide, show 11840/2 = 5920 from by decide, show 11840/3 = 3946 from by decide, show 11840/4 = 2960 from by decide, show 11840/5 = 2368 from by decide, show 11840/6 = 1973 from by decide, show 11840/7 = 1691 from by decide, show 11840/8 = 1480 from by decide, show 11840/9 = 1315 from by decide, show 11840/10 = 1184 from by decide]
    exact comparison_11840
  · rw [show 8000+40*97 = 11880 from by decide]
    simp only [Row, show 11880+40 = 11920 from by decide, show 11880/2 = 5940 from by decide, show 11880/3 = 3960 from by decide, show 11880/4 = 2970 from by decide, show 11880/5 = 2376 from by decide, show 11880/6 = 1980 from by decide, show 11880/7 = 1697 from by decide, show 11880/8 = 1485 from by decide, show 11880/9 = 1320 from by decide, show 11880/10 = 1188 from by decide]
    exact comparison_11880
  · rw [show 8000+40*98 = 11920 from by decide]
    simp only [Row, show 11920+40 = 11960 from by decide, show 11920/2 = 5960 from by decide, show 11920/3 = 3973 from by decide, show 11920/4 = 2980 from by decide, show 11920/5 = 2384 from by decide, show 11920/6 = 1986 from by decide, show 11920/7 = 1702 from by decide, show 11920/8 = 1490 from by decide, show 11920/9 = 1324 from by decide, show 11920/10 = 1192 from by decide]
    exact comparison_11920
  · rw [show 8000+40*99 = 11960 from by decide]
    simp only [Row, show 11960+40 = 12000 from by decide, show 11960/2 = 5980 from by decide, show 11960/3 = 3986 from by decide, show 11960/4 = 2990 from by decide, show 11960/5 = 2392 from by decide, show 11960/6 = 1993 from by decide, show 11960/7 = 1708 from by decide, show 11960/8 = 1495 from by decide, show 11960/9 = 1328 from by decide, show 11960/10 = 1196 from by decide]
    exact comparison_11960

private theorem rowGroup_100 (k : ℕ) (h1 : 100 ≤ k) (h2 : k < 150) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*100 = 12000 from by decide]
    simp only [Row, show 12000+40 = 12040 from by decide, show 12000/2 = 6000 from by decide, show 12000/3 = 4000 from by decide, show 12000/4 = 3000 from by decide, show 12000/5 = 2400 from by decide, show 12000/6 = 2000 from by decide, show 12000/7 = 1714 from by decide, show 12000/8 = 1500 from by decide, show 12000/9 = 1333 from by decide, show 12000/10 = 1200 from by decide]
    exact comparison_12000
  · rw [show 8000+40*101 = 12040 from by decide]
    simp only [Row, show 12040+40 = 12080 from by decide, show 12040/2 = 6020 from by decide, show 12040/3 = 4013 from by decide, show 12040/4 = 3010 from by decide, show 12040/5 = 2408 from by decide, show 12040/6 = 2006 from by decide, show 12040/7 = 1720 from by decide, show 12040/8 = 1505 from by decide, show 12040/9 = 1337 from by decide, show 12040/10 = 1204 from by decide]
    exact comparison_12040
  · rw [show 8000+40*102 = 12080 from by decide]
    simp only [Row, show 12080+40 = 12120 from by decide, show 12080/2 = 6040 from by decide, show 12080/3 = 4026 from by decide, show 12080/4 = 3020 from by decide, show 12080/5 = 2416 from by decide, show 12080/6 = 2013 from by decide, show 12080/7 = 1725 from by decide, show 12080/8 = 1510 from by decide, show 12080/9 = 1342 from by decide, show 12080/10 = 1208 from by decide]
    exact comparison_12080
  · rw [show 8000+40*103 = 12120 from by decide]
    simp only [Row, show 12120+40 = 12160 from by decide, show 12120/2 = 6060 from by decide, show 12120/3 = 4040 from by decide, show 12120/4 = 3030 from by decide, show 12120/5 = 2424 from by decide, show 12120/6 = 2020 from by decide, show 12120/7 = 1731 from by decide, show 12120/8 = 1515 from by decide, show 12120/9 = 1346 from by decide, show 12120/10 = 1212 from by decide]
    exact comparison_12120
  · rw [show 8000+40*104 = 12160 from by decide]
    simp only [Row, show 12160+40 = 12200 from by decide, show 12160/2 = 6080 from by decide, show 12160/3 = 4053 from by decide, show 12160/4 = 3040 from by decide, show 12160/5 = 2432 from by decide, show 12160/6 = 2026 from by decide, show 12160/7 = 1737 from by decide, show 12160/8 = 1520 from by decide, show 12160/9 = 1351 from by decide, show 12160/10 = 1216 from by decide]
    exact comparison_12160
  · rw [show 8000+40*105 = 12200 from by decide]
    simp only [Row, show 12200+40 = 12240 from by decide, show 12200/2 = 6100 from by decide, show 12200/3 = 4066 from by decide, show 12200/4 = 3050 from by decide, show 12200/5 = 2440 from by decide, show 12200/6 = 2033 from by decide, show 12200/7 = 1742 from by decide, show 12200/8 = 1525 from by decide, show 12200/9 = 1355 from by decide, show 12200/10 = 1220 from by decide]
    exact comparison_12200
  · rw [show 8000+40*106 = 12240 from by decide]
    simp only [Row, show 12240+40 = 12280 from by decide, show 12240/2 = 6120 from by decide, show 12240/3 = 4080 from by decide, show 12240/4 = 3060 from by decide, show 12240/5 = 2448 from by decide, show 12240/6 = 2040 from by decide, show 12240/7 = 1748 from by decide, show 12240/8 = 1530 from by decide, show 12240/9 = 1360 from by decide, show 12240/10 = 1224 from by decide]
    exact comparison_12240
  · rw [show 8000+40*107 = 12280 from by decide]
    simp only [Row, show 12280+40 = 12320 from by decide, show 12280/2 = 6140 from by decide, show 12280/3 = 4093 from by decide, show 12280/4 = 3070 from by decide, show 12280/5 = 2456 from by decide, show 12280/6 = 2046 from by decide, show 12280/7 = 1754 from by decide, show 12280/8 = 1535 from by decide, show 12280/9 = 1364 from by decide, show 12280/10 = 1228 from by decide]
    exact comparison_12280
  · rw [show 8000+40*108 = 12320 from by decide]
    simp only [Row, show 12320+40 = 12360 from by decide, show 12320/2 = 6160 from by decide, show 12320/3 = 4106 from by decide, show 12320/4 = 3080 from by decide, show 12320/5 = 2464 from by decide, show 12320/6 = 2053 from by decide, show 12320/7 = 1760 from by decide, show 12320/8 = 1540 from by decide, show 12320/9 = 1368 from by decide, show 12320/10 = 1232 from by decide]
    exact comparison_12320
  · rw [show 8000+40*109 = 12360 from by decide]
    simp only [Row, show 12360+40 = 12400 from by decide, show 12360/2 = 6180 from by decide, show 12360/3 = 4120 from by decide, show 12360/4 = 3090 from by decide, show 12360/5 = 2472 from by decide, show 12360/6 = 2060 from by decide, show 12360/7 = 1765 from by decide, show 12360/8 = 1545 from by decide, show 12360/9 = 1373 from by decide, show 12360/10 = 1236 from by decide]
    exact comparison_12360
  · rw [show 8000+40*110 = 12400 from by decide]
    simp only [Row, show 12400+40 = 12440 from by decide, show 12400/2 = 6200 from by decide, show 12400/3 = 4133 from by decide, show 12400/4 = 3100 from by decide, show 12400/5 = 2480 from by decide, show 12400/6 = 2066 from by decide, show 12400/7 = 1771 from by decide, show 12400/8 = 1550 from by decide, show 12400/9 = 1377 from by decide, show 12400/10 = 1240 from by decide]
    exact comparison_12400
  · rw [show 8000+40*111 = 12440 from by decide]
    simp only [Row, show 12440+40 = 12480 from by decide, show 12440/2 = 6220 from by decide, show 12440/3 = 4146 from by decide, show 12440/4 = 3110 from by decide, show 12440/5 = 2488 from by decide, show 12440/6 = 2073 from by decide, show 12440/7 = 1777 from by decide, show 12440/8 = 1555 from by decide, show 12440/9 = 1382 from by decide, show 12440/10 = 1244 from by decide]
    exact comparison_12440
  · rw [show 8000+40*112 = 12480 from by decide]
    simp only [Row, show 12480+40 = 12520 from by decide, show 12480/2 = 6240 from by decide, show 12480/3 = 4160 from by decide, show 12480/4 = 3120 from by decide, show 12480/5 = 2496 from by decide, show 12480/6 = 2080 from by decide, show 12480/7 = 1782 from by decide, show 12480/8 = 1560 from by decide, show 12480/9 = 1386 from by decide, show 12480/10 = 1248 from by decide]
    exact comparison_12480
  · rw [show 8000+40*113 = 12520 from by decide]
    simp only [Row, show 12520+40 = 12560 from by decide, show 12520/2 = 6260 from by decide, show 12520/3 = 4173 from by decide, show 12520/4 = 3130 from by decide, show 12520/5 = 2504 from by decide, show 12520/6 = 2086 from by decide, show 12520/7 = 1788 from by decide, show 12520/8 = 1565 from by decide, show 12520/9 = 1391 from by decide, show 12520/10 = 1252 from by decide]
    exact comparison_12520
  · rw [show 8000+40*114 = 12560 from by decide]
    simp only [Row, show 12560+40 = 12600 from by decide, show 12560/2 = 6280 from by decide, show 12560/3 = 4186 from by decide, show 12560/4 = 3140 from by decide, show 12560/5 = 2512 from by decide, show 12560/6 = 2093 from by decide, show 12560/7 = 1794 from by decide, show 12560/8 = 1570 from by decide, show 12560/9 = 1395 from by decide, show 12560/10 = 1256 from by decide]
    exact comparison_12560
  · rw [show 8000+40*115 = 12600 from by decide]
    simp only [Row, show 12600+40 = 12640 from by decide, show 12600/2 = 6300 from by decide, show 12600/3 = 4200 from by decide, show 12600/4 = 3150 from by decide, show 12600/5 = 2520 from by decide, show 12600/6 = 2100 from by decide, show 12600/7 = 1800 from by decide, show 12600/8 = 1575 from by decide, show 12600/9 = 1400 from by decide, show 12600/10 = 1260 from by decide]
    exact comparison_12600
  · rw [show 8000+40*116 = 12640 from by decide]
    simp only [Row, show 12640+40 = 12680 from by decide, show 12640/2 = 6320 from by decide, show 12640/3 = 4213 from by decide, show 12640/4 = 3160 from by decide, show 12640/5 = 2528 from by decide, show 12640/6 = 2106 from by decide, show 12640/7 = 1805 from by decide, show 12640/8 = 1580 from by decide, show 12640/9 = 1404 from by decide, show 12640/10 = 1264 from by decide]
    exact comparison_12640
  · rw [show 8000+40*117 = 12680 from by decide]
    simp only [Row, show 12680+40 = 12720 from by decide, show 12680/2 = 6340 from by decide, show 12680/3 = 4226 from by decide, show 12680/4 = 3170 from by decide, show 12680/5 = 2536 from by decide, show 12680/6 = 2113 from by decide, show 12680/7 = 1811 from by decide, show 12680/8 = 1585 from by decide, show 12680/9 = 1408 from by decide, show 12680/10 = 1268 from by decide]
    exact comparison_12680
  · rw [show 8000+40*118 = 12720 from by decide]
    simp only [Row, show 12720+40 = 12760 from by decide, show 12720/2 = 6360 from by decide, show 12720/3 = 4240 from by decide, show 12720/4 = 3180 from by decide, show 12720/5 = 2544 from by decide, show 12720/6 = 2120 from by decide, show 12720/7 = 1817 from by decide, show 12720/8 = 1590 from by decide, show 12720/9 = 1413 from by decide, show 12720/10 = 1272 from by decide]
    exact comparison_12720
  · rw [show 8000+40*119 = 12760 from by decide]
    simp only [Row, show 12760+40 = 12800 from by decide, show 12760/2 = 6380 from by decide, show 12760/3 = 4253 from by decide, show 12760/4 = 3190 from by decide, show 12760/5 = 2552 from by decide, show 12760/6 = 2126 from by decide, show 12760/7 = 1822 from by decide, show 12760/8 = 1595 from by decide, show 12760/9 = 1417 from by decide, show 12760/10 = 1276 from by decide]
    exact comparison_12760
  · rw [show 8000+40*120 = 12800 from by decide]
    simp only [Row, show 12800+40 = 12840 from by decide, show 12800/2 = 6400 from by decide, show 12800/3 = 4266 from by decide, show 12800/4 = 3200 from by decide, show 12800/5 = 2560 from by decide, show 12800/6 = 2133 from by decide, show 12800/7 = 1828 from by decide, show 12800/8 = 1600 from by decide, show 12800/9 = 1422 from by decide, show 12800/10 = 1280 from by decide]
    exact comparison_12800
  · rw [show 8000+40*121 = 12840 from by decide]
    simp only [Row, show 12840+40 = 12880 from by decide, show 12840/2 = 6420 from by decide, show 12840/3 = 4280 from by decide, show 12840/4 = 3210 from by decide, show 12840/5 = 2568 from by decide, show 12840/6 = 2140 from by decide, show 12840/7 = 1834 from by decide, show 12840/8 = 1605 from by decide, show 12840/9 = 1426 from by decide, show 12840/10 = 1284 from by decide]
    exact comparison_12840
  · rw [show 8000+40*122 = 12880 from by decide]
    simp only [Row, show 12880+40 = 12920 from by decide, show 12880/2 = 6440 from by decide, show 12880/3 = 4293 from by decide, show 12880/4 = 3220 from by decide, show 12880/5 = 2576 from by decide, show 12880/6 = 2146 from by decide, show 12880/7 = 1840 from by decide, show 12880/8 = 1610 from by decide, show 12880/9 = 1431 from by decide, show 12880/10 = 1288 from by decide]
    exact comparison_12880
  · rw [show 8000+40*123 = 12920 from by decide]
    simp only [Row, show 12920+40 = 12960 from by decide, show 12920/2 = 6460 from by decide, show 12920/3 = 4306 from by decide, show 12920/4 = 3230 from by decide, show 12920/5 = 2584 from by decide, show 12920/6 = 2153 from by decide, show 12920/7 = 1845 from by decide, show 12920/8 = 1615 from by decide, show 12920/9 = 1435 from by decide, show 12920/10 = 1292 from by decide]
    exact comparison_12920
  · rw [show 8000+40*124 = 12960 from by decide]
    simp only [Row, show 12960+40 = 13000 from by decide, show 12960/2 = 6480 from by decide, show 12960/3 = 4320 from by decide, show 12960/4 = 3240 from by decide, show 12960/5 = 2592 from by decide, show 12960/6 = 2160 from by decide, show 12960/7 = 1851 from by decide, show 12960/8 = 1620 from by decide, show 12960/9 = 1440 from by decide, show 12960/10 = 1296 from by decide]
    exact comparison_12960
  · rw [show 8000+40*125 = 13000 from by decide]
    simp only [Row, show 13000+40 = 13040 from by decide, show 13000/2 = 6500 from by decide, show 13000/3 = 4333 from by decide, show 13000/4 = 3250 from by decide, show 13000/5 = 2600 from by decide, show 13000/6 = 2166 from by decide, show 13000/7 = 1857 from by decide, show 13000/8 = 1625 from by decide, show 13000/9 = 1444 from by decide, show 13000/10 = 1300 from by decide]
    exact comparison_13000
  · rw [show 8000+40*126 = 13040 from by decide]
    simp only [Row, show 13040+40 = 13080 from by decide, show 13040/2 = 6520 from by decide, show 13040/3 = 4346 from by decide, show 13040/4 = 3260 from by decide, show 13040/5 = 2608 from by decide, show 13040/6 = 2173 from by decide, show 13040/7 = 1862 from by decide, show 13040/8 = 1630 from by decide, show 13040/9 = 1448 from by decide, show 13040/10 = 1304 from by decide]
    exact comparison_13040
  · rw [show 8000+40*127 = 13080 from by decide]
    simp only [Row, show 13080+40 = 13120 from by decide, show 13080/2 = 6540 from by decide, show 13080/3 = 4360 from by decide, show 13080/4 = 3270 from by decide, show 13080/5 = 2616 from by decide, show 13080/6 = 2180 from by decide, show 13080/7 = 1868 from by decide, show 13080/8 = 1635 from by decide, show 13080/9 = 1453 from by decide, show 13080/10 = 1308 from by decide]
    exact comparison_13080
  · rw [show 8000+40*128 = 13120 from by decide]
    simp only [Row, show 13120+40 = 13160 from by decide, show 13120/2 = 6560 from by decide, show 13120/3 = 4373 from by decide, show 13120/4 = 3280 from by decide, show 13120/5 = 2624 from by decide, show 13120/6 = 2186 from by decide, show 13120/7 = 1874 from by decide, show 13120/8 = 1640 from by decide, show 13120/9 = 1457 from by decide, show 13120/10 = 1312 from by decide]
    exact comparison_13120
  · rw [show 8000+40*129 = 13160 from by decide]
    simp only [Row, show 13160+40 = 13200 from by decide, show 13160/2 = 6580 from by decide, show 13160/3 = 4386 from by decide, show 13160/4 = 3290 from by decide, show 13160/5 = 2632 from by decide, show 13160/6 = 2193 from by decide, show 13160/7 = 1880 from by decide, show 13160/8 = 1645 from by decide, show 13160/9 = 1462 from by decide, show 13160/10 = 1316 from by decide]
    exact comparison_13160
  · rw [show 8000+40*130 = 13200 from by decide]
    simp only [Row, show 13200+40 = 13240 from by decide, show 13200/2 = 6600 from by decide, show 13200/3 = 4400 from by decide, show 13200/4 = 3300 from by decide, show 13200/5 = 2640 from by decide, show 13200/6 = 2200 from by decide, show 13200/7 = 1885 from by decide, show 13200/8 = 1650 from by decide, show 13200/9 = 1466 from by decide, show 13200/10 = 1320 from by decide]
    exact comparison_13200
  · rw [show 8000+40*131 = 13240 from by decide]
    simp only [Row, show 13240+40 = 13280 from by decide, show 13240/2 = 6620 from by decide, show 13240/3 = 4413 from by decide, show 13240/4 = 3310 from by decide, show 13240/5 = 2648 from by decide, show 13240/6 = 2206 from by decide, show 13240/7 = 1891 from by decide, show 13240/8 = 1655 from by decide, show 13240/9 = 1471 from by decide, show 13240/10 = 1324 from by decide]
    exact comparison_13240
  · rw [show 8000+40*132 = 13280 from by decide]
    simp only [Row, show 13280+40 = 13320 from by decide, show 13280/2 = 6640 from by decide, show 13280/3 = 4426 from by decide, show 13280/4 = 3320 from by decide, show 13280/5 = 2656 from by decide, show 13280/6 = 2213 from by decide, show 13280/7 = 1897 from by decide, show 13280/8 = 1660 from by decide, show 13280/9 = 1475 from by decide, show 13280/10 = 1328 from by decide]
    exact comparison_13280
  · rw [show 8000+40*133 = 13320 from by decide]
    simp only [Row, show 13320+40 = 13360 from by decide, show 13320/2 = 6660 from by decide, show 13320/3 = 4440 from by decide, show 13320/4 = 3330 from by decide, show 13320/5 = 2664 from by decide, show 13320/6 = 2220 from by decide, show 13320/7 = 1902 from by decide, show 13320/8 = 1665 from by decide, show 13320/9 = 1480 from by decide, show 13320/10 = 1332 from by decide]
    exact comparison_13320
  · rw [show 8000+40*134 = 13360 from by decide]
    simp only [Row, show 13360+40 = 13400 from by decide, show 13360/2 = 6680 from by decide, show 13360/3 = 4453 from by decide, show 13360/4 = 3340 from by decide, show 13360/5 = 2672 from by decide, show 13360/6 = 2226 from by decide, show 13360/7 = 1908 from by decide, show 13360/8 = 1670 from by decide, show 13360/9 = 1484 from by decide, show 13360/10 = 1336 from by decide]
    exact comparison_13360
  · rw [show 8000+40*135 = 13400 from by decide]
    simp only [Row, show 13400+40 = 13440 from by decide, show 13400/2 = 6700 from by decide, show 13400/3 = 4466 from by decide, show 13400/4 = 3350 from by decide, show 13400/5 = 2680 from by decide, show 13400/6 = 2233 from by decide, show 13400/7 = 1914 from by decide, show 13400/8 = 1675 from by decide, show 13400/9 = 1488 from by decide, show 13400/10 = 1340 from by decide]
    exact comparison_13400
  · rw [show 8000+40*136 = 13440 from by decide]
    simp only [Row, show 13440+40 = 13480 from by decide, show 13440/2 = 6720 from by decide, show 13440/3 = 4480 from by decide, show 13440/4 = 3360 from by decide, show 13440/5 = 2688 from by decide, show 13440/6 = 2240 from by decide, show 13440/7 = 1920 from by decide, show 13440/8 = 1680 from by decide, show 13440/9 = 1493 from by decide, show 13440/10 = 1344 from by decide]
    exact comparison_13440
  · rw [show 8000+40*137 = 13480 from by decide]
    simp only [Row, show 13480+40 = 13520 from by decide, show 13480/2 = 6740 from by decide, show 13480/3 = 4493 from by decide, show 13480/4 = 3370 from by decide, show 13480/5 = 2696 from by decide, show 13480/6 = 2246 from by decide, show 13480/7 = 1925 from by decide, show 13480/8 = 1685 from by decide, show 13480/9 = 1497 from by decide, show 13480/10 = 1348 from by decide]
    exact comparison_13480
  · rw [show 8000+40*138 = 13520 from by decide]
    simp only [Row, show 13520+40 = 13560 from by decide, show 13520/2 = 6760 from by decide, show 13520/3 = 4506 from by decide, show 13520/4 = 3380 from by decide, show 13520/5 = 2704 from by decide, show 13520/6 = 2253 from by decide, show 13520/7 = 1931 from by decide, show 13520/8 = 1690 from by decide, show 13520/9 = 1502 from by decide, show 13520/10 = 1352 from by decide]
    exact comparison_13520
  · rw [show 8000+40*139 = 13560 from by decide]
    simp only [Row, show 13560+40 = 13600 from by decide, show 13560/2 = 6780 from by decide, show 13560/3 = 4520 from by decide, show 13560/4 = 3390 from by decide, show 13560/5 = 2712 from by decide, show 13560/6 = 2260 from by decide, show 13560/7 = 1937 from by decide, show 13560/8 = 1695 from by decide, show 13560/9 = 1506 from by decide, show 13560/10 = 1356 from by decide]
    exact comparison_13560
  · rw [show 8000+40*140 = 13600 from by decide]
    simp only [Row, show 13600+40 = 13640 from by decide, show 13600/2 = 6800 from by decide, show 13600/3 = 4533 from by decide, show 13600/4 = 3400 from by decide, show 13600/5 = 2720 from by decide, show 13600/6 = 2266 from by decide, show 13600/7 = 1942 from by decide, show 13600/8 = 1700 from by decide, show 13600/9 = 1511 from by decide, show 13600/10 = 1360 from by decide]
    exact comparison_13600
  · rw [show 8000+40*141 = 13640 from by decide]
    simp only [Row, show 13640+40 = 13680 from by decide, show 13640/2 = 6820 from by decide, show 13640/3 = 4546 from by decide, show 13640/4 = 3410 from by decide, show 13640/5 = 2728 from by decide, show 13640/6 = 2273 from by decide, show 13640/7 = 1948 from by decide, show 13640/8 = 1705 from by decide, show 13640/9 = 1515 from by decide, show 13640/10 = 1364 from by decide]
    exact comparison_13640
  · rw [show 8000+40*142 = 13680 from by decide]
    simp only [Row, show 13680+40 = 13720 from by decide, show 13680/2 = 6840 from by decide, show 13680/3 = 4560 from by decide, show 13680/4 = 3420 from by decide, show 13680/5 = 2736 from by decide, show 13680/6 = 2280 from by decide, show 13680/7 = 1954 from by decide, show 13680/8 = 1710 from by decide, show 13680/9 = 1520 from by decide, show 13680/10 = 1368 from by decide]
    exact comparison_13680
  · rw [show 8000+40*143 = 13720 from by decide]
    simp only [Row, show 13720+40 = 13760 from by decide, show 13720/2 = 6860 from by decide, show 13720/3 = 4573 from by decide, show 13720/4 = 3430 from by decide, show 13720/5 = 2744 from by decide, show 13720/6 = 2286 from by decide, show 13720/7 = 1960 from by decide, show 13720/8 = 1715 from by decide, show 13720/9 = 1524 from by decide, show 13720/10 = 1372 from by decide]
    exact comparison_13720
  · rw [show 8000+40*144 = 13760 from by decide]
    simp only [Row, show 13760+40 = 13800 from by decide, show 13760/2 = 6880 from by decide, show 13760/3 = 4586 from by decide, show 13760/4 = 3440 from by decide, show 13760/5 = 2752 from by decide, show 13760/6 = 2293 from by decide, show 13760/7 = 1965 from by decide, show 13760/8 = 1720 from by decide, show 13760/9 = 1528 from by decide, show 13760/10 = 1376 from by decide]
    exact comparison_13760
  · rw [show 8000+40*145 = 13800 from by decide]
    simp only [Row, show 13800+40 = 13840 from by decide, show 13800/2 = 6900 from by decide, show 13800/3 = 4600 from by decide, show 13800/4 = 3450 from by decide, show 13800/5 = 2760 from by decide, show 13800/6 = 2300 from by decide, show 13800/7 = 1971 from by decide, show 13800/8 = 1725 from by decide, show 13800/9 = 1533 from by decide, show 13800/10 = 1380 from by decide]
    exact comparison_13800
  · rw [show 8000+40*146 = 13840 from by decide]
    simp only [Row, show 13840+40 = 13880 from by decide, show 13840/2 = 6920 from by decide, show 13840/3 = 4613 from by decide, show 13840/4 = 3460 from by decide, show 13840/5 = 2768 from by decide, show 13840/6 = 2306 from by decide, show 13840/7 = 1977 from by decide, show 13840/8 = 1730 from by decide, show 13840/9 = 1537 from by decide, show 13840/10 = 1384 from by decide]
    exact comparison_13840
  · rw [show 8000+40*147 = 13880 from by decide]
    simp only [Row, show 13880+40 = 13920 from by decide, show 13880/2 = 6940 from by decide, show 13880/3 = 4626 from by decide, show 13880/4 = 3470 from by decide, show 13880/5 = 2776 from by decide, show 13880/6 = 2313 from by decide, show 13880/7 = 1982 from by decide, show 13880/8 = 1735 from by decide, show 13880/9 = 1542 from by decide, show 13880/10 = 1388 from by decide]
    exact comparison_13880
  · rw [show 8000+40*148 = 13920 from by decide]
    simp only [Row, show 13920+40 = 13960 from by decide, show 13920/2 = 6960 from by decide, show 13920/3 = 4640 from by decide, show 13920/4 = 3480 from by decide, show 13920/5 = 2784 from by decide, show 13920/6 = 2320 from by decide, show 13920/7 = 1988 from by decide, show 13920/8 = 1740 from by decide, show 13920/9 = 1546 from by decide, show 13920/10 = 1392 from by decide]
    exact comparison_13920
  · rw [show 8000+40*149 = 13960 from by decide]
    simp only [Row, show 13960+40 = 14000 from by decide, show 13960/2 = 6980 from by decide, show 13960/3 = 4653 from by decide, show 13960/4 = 3490 from by decide, show 13960/5 = 2792 from by decide, show 13960/6 = 2326 from by decide, show 13960/7 = 1994 from by decide, show 13960/8 = 1745 from by decide, show 13960/9 = 1551 from by decide, show 13960/10 = 1396 from by decide]
    exact comparison_13960

private theorem rowGroup_150 (k : ℕ) (h1 : 150 ≤ k) (h2 : k < 200) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*150 = 14000 from by decide]
    simp only [Row, show 14000+40 = 14040 from by decide, show 14000/2 = 7000 from by decide, show 14000/3 = 4666 from by decide, show 14000/4 = 3500 from by decide, show 14000/5 = 2800 from by decide, show 14000/6 = 2333 from by decide, show 14000/7 = 2000 from by decide, show 14000/8 = 1750 from by decide, show 14000/9 = 1555 from by decide, show 14000/10 = 1400 from by decide]
    exact comparison_14000
  · rw [show 8000+40*151 = 14040 from by decide]
    simp only [Row, show 14040+40 = 14080 from by decide, show 14040/2 = 7020 from by decide, show 14040/3 = 4680 from by decide, show 14040/4 = 3510 from by decide, show 14040/5 = 2808 from by decide, show 14040/6 = 2340 from by decide, show 14040/7 = 2005 from by decide, show 14040/8 = 1755 from by decide, show 14040/9 = 1560 from by decide, show 14040/10 = 1404 from by decide]
    exact comparison_14040
  · rw [show 8000+40*152 = 14080 from by decide]
    simp only [Row, show 14080+40 = 14120 from by decide, show 14080/2 = 7040 from by decide, show 14080/3 = 4693 from by decide, show 14080/4 = 3520 from by decide, show 14080/5 = 2816 from by decide, show 14080/6 = 2346 from by decide, show 14080/7 = 2011 from by decide, show 14080/8 = 1760 from by decide, show 14080/9 = 1564 from by decide, show 14080/10 = 1408 from by decide]
    exact comparison_14080
  · rw [show 8000+40*153 = 14120 from by decide]
    simp only [Row, show 14120+40 = 14160 from by decide, show 14120/2 = 7060 from by decide, show 14120/3 = 4706 from by decide, show 14120/4 = 3530 from by decide, show 14120/5 = 2824 from by decide, show 14120/6 = 2353 from by decide, show 14120/7 = 2017 from by decide, show 14120/8 = 1765 from by decide, show 14120/9 = 1568 from by decide, show 14120/10 = 1412 from by decide]
    exact comparison_14120
  · rw [show 8000+40*154 = 14160 from by decide]
    simp only [Row, show 14160+40 = 14200 from by decide, show 14160/2 = 7080 from by decide, show 14160/3 = 4720 from by decide, show 14160/4 = 3540 from by decide, show 14160/5 = 2832 from by decide, show 14160/6 = 2360 from by decide, show 14160/7 = 2022 from by decide, show 14160/8 = 1770 from by decide, show 14160/9 = 1573 from by decide, show 14160/10 = 1416 from by decide]
    exact comparison_14160
  · rw [show 8000+40*155 = 14200 from by decide]
    simp only [Row, show 14200+40 = 14240 from by decide, show 14200/2 = 7100 from by decide, show 14200/3 = 4733 from by decide, show 14200/4 = 3550 from by decide, show 14200/5 = 2840 from by decide, show 14200/6 = 2366 from by decide, show 14200/7 = 2028 from by decide, show 14200/8 = 1775 from by decide, show 14200/9 = 1577 from by decide, show 14200/10 = 1420 from by decide]
    exact comparison_14200
  · rw [show 8000+40*156 = 14240 from by decide]
    simp only [Row, show 14240+40 = 14280 from by decide, show 14240/2 = 7120 from by decide, show 14240/3 = 4746 from by decide, show 14240/4 = 3560 from by decide, show 14240/5 = 2848 from by decide, show 14240/6 = 2373 from by decide, show 14240/7 = 2034 from by decide, show 14240/8 = 1780 from by decide, show 14240/9 = 1582 from by decide, show 14240/10 = 1424 from by decide]
    exact comparison_14240
  · rw [show 8000+40*157 = 14280 from by decide]
    simp only [Row, show 14280+40 = 14320 from by decide, show 14280/2 = 7140 from by decide, show 14280/3 = 4760 from by decide, show 14280/4 = 3570 from by decide, show 14280/5 = 2856 from by decide, show 14280/6 = 2380 from by decide, show 14280/7 = 2040 from by decide, show 14280/8 = 1785 from by decide, show 14280/9 = 1586 from by decide, show 14280/10 = 1428 from by decide]
    exact comparison_14280
  · rw [show 8000+40*158 = 14320 from by decide]
    simp only [Row, show 14320+40 = 14360 from by decide, show 14320/2 = 7160 from by decide, show 14320/3 = 4773 from by decide, show 14320/4 = 3580 from by decide, show 14320/5 = 2864 from by decide, show 14320/6 = 2386 from by decide, show 14320/7 = 2045 from by decide, show 14320/8 = 1790 from by decide, show 14320/9 = 1591 from by decide, show 14320/10 = 1432 from by decide]
    exact comparison_14320
  · rw [show 8000+40*159 = 14360 from by decide]
    simp only [Row, show 14360+40 = 14400 from by decide, show 14360/2 = 7180 from by decide, show 14360/3 = 4786 from by decide, show 14360/4 = 3590 from by decide, show 14360/5 = 2872 from by decide, show 14360/6 = 2393 from by decide, show 14360/7 = 2051 from by decide, show 14360/8 = 1795 from by decide, show 14360/9 = 1595 from by decide, show 14360/10 = 1436 from by decide]
    exact comparison_14360
  · rw [show 8000+40*160 = 14400 from by decide]
    simp only [Row, show 14400+40 = 14440 from by decide, show 14400/2 = 7200 from by decide, show 14400/3 = 4800 from by decide, show 14400/4 = 3600 from by decide, show 14400/5 = 2880 from by decide, show 14400/6 = 2400 from by decide, show 14400/7 = 2057 from by decide, show 14400/8 = 1800 from by decide, show 14400/9 = 1600 from by decide, show 14400/10 = 1440 from by decide]
    exact comparison_14400
  · rw [show 8000+40*161 = 14440 from by decide]
    simp only [Row, show 14440+40 = 14480 from by decide, show 14440/2 = 7220 from by decide, show 14440/3 = 4813 from by decide, show 14440/4 = 3610 from by decide, show 14440/5 = 2888 from by decide, show 14440/6 = 2406 from by decide, show 14440/7 = 2062 from by decide, show 14440/8 = 1805 from by decide, show 14440/9 = 1604 from by decide, show 14440/10 = 1444 from by decide]
    exact comparison_14440
  · rw [show 8000+40*162 = 14480 from by decide]
    simp only [Row, show 14480+40 = 14520 from by decide, show 14480/2 = 7240 from by decide, show 14480/3 = 4826 from by decide, show 14480/4 = 3620 from by decide, show 14480/5 = 2896 from by decide, show 14480/6 = 2413 from by decide, show 14480/7 = 2068 from by decide, show 14480/8 = 1810 from by decide, show 14480/9 = 1608 from by decide, show 14480/10 = 1448 from by decide]
    exact comparison_14480
  · rw [show 8000+40*163 = 14520 from by decide]
    simp only [Row, show 14520+40 = 14560 from by decide, show 14520/2 = 7260 from by decide, show 14520/3 = 4840 from by decide, show 14520/4 = 3630 from by decide, show 14520/5 = 2904 from by decide, show 14520/6 = 2420 from by decide, show 14520/7 = 2074 from by decide, show 14520/8 = 1815 from by decide, show 14520/9 = 1613 from by decide, show 14520/10 = 1452 from by decide]
    exact comparison_14520
  · rw [show 8000+40*164 = 14560 from by decide]
    simp only [Row, show 14560+40 = 14600 from by decide, show 14560/2 = 7280 from by decide, show 14560/3 = 4853 from by decide, show 14560/4 = 3640 from by decide, show 14560/5 = 2912 from by decide, show 14560/6 = 2426 from by decide, show 14560/7 = 2080 from by decide, show 14560/8 = 1820 from by decide, show 14560/9 = 1617 from by decide, show 14560/10 = 1456 from by decide]
    exact comparison_14560
  · rw [show 8000+40*165 = 14600 from by decide]
    simp only [Row, show 14600+40 = 14640 from by decide, show 14600/2 = 7300 from by decide, show 14600/3 = 4866 from by decide, show 14600/4 = 3650 from by decide, show 14600/5 = 2920 from by decide, show 14600/6 = 2433 from by decide, show 14600/7 = 2085 from by decide, show 14600/8 = 1825 from by decide, show 14600/9 = 1622 from by decide, show 14600/10 = 1460 from by decide]
    exact comparison_14600
  · rw [show 8000+40*166 = 14640 from by decide]
    simp only [Row, show 14640+40 = 14680 from by decide, show 14640/2 = 7320 from by decide, show 14640/3 = 4880 from by decide, show 14640/4 = 3660 from by decide, show 14640/5 = 2928 from by decide, show 14640/6 = 2440 from by decide, show 14640/7 = 2091 from by decide, show 14640/8 = 1830 from by decide, show 14640/9 = 1626 from by decide, show 14640/10 = 1464 from by decide]
    exact comparison_14640
  · rw [show 8000+40*167 = 14680 from by decide]
    simp only [Row, show 14680+40 = 14720 from by decide, show 14680/2 = 7340 from by decide, show 14680/3 = 4893 from by decide, show 14680/4 = 3670 from by decide, show 14680/5 = 2936 from by decide, show 14680/6 = 2446 from by decide, show 14680/7 = 2097 from by decide, show 14680/8 = 1835 from by decide, show 14680/9 = 1631 from by decide, show 14680/10 = 1468 from by decide]
    exact comparison_14680
  · rw [show 8000+40*168 = 14720 from by decide]
    simp only [Row, show 14720+40 = 14760 from by decide, show 14720/2 = 7360 from by decide, show 14720/3 = 4906 from by decide, show 14720/4 = 3680 from by decide, show 14720/5 = 2944 from by decide, show 14720/6 = 2453 from by decide, show 14720/7 = 2102 from by decide, show 14720/8 = 1840 from by decide, show 14720/9 = 1635 from by decide, show 14720/10 = 1472 from by decide]
    exact comparison_14720
  · rw [show 8000+40*169 = 14760 from by decide]
    simp only [Row, show 14760+40 = 14800 from by decide, show 14760/2 = 7380 from by decide, show 14760/3 = 4920 from by decide, show 14760/4 = 3690 from by decide, show 14760/5 = 2952 from by decide, show 14760/6 = 2460 from by decide, show 14760/7 = 2108 from by decide, show 14760/8 = 1845 from by decide, show 14760/9 = 1640 from by decide, show 14760/10 = 1476 from by decide]
    exact comparison_14760
  · rw [show 8000+40*170 = 14800 from by decide]
    simp only [Row, show 14800+40 = 14840 from by decide, show 14800/2 = 7400 from by decide, show 14800/3 = 4933 from by decide, show 14800/4 = 3700 from by decide, show 14800/5 = 2960 from by decide, show 14800/6 = 2466 from by decide, show 14800/7 = 2114 from by decide, show 14800/8 = 1850 from by decide, show 14800/9 = 1644 from by decide, show 14800/10 = 1480 from by decide]
    exact comparison_14800
  · rw [show 8000+40*171 = 14840 from by decide]
    simp only [Row, show 14840+40 = 14880 from by decide, show 14840/2 = 7420 from by decide, show 14840/3 = 4946 from by decide, show 14840/4 = 3710 from by decide, show 14840/5 = 2968 from by decide, show 14840/6 = 2473 from by decide, show 14840/7 = 2120 from by decide, show 14840/8 = 1855 from by decide, show 14840/9 = 1648 from by decide, show 14840/10 = 1484 from by decide]
    exact comparison_14840
  · rw [show 8000+40*172 = 14880 from by decide]
    simp only [Row, show 14880+40 = 14920 from by decide, show 14880/2 = 7440 from by decide, show 14880/3 = 4960 from by decide, show 14880/4 = 3720 from by decide, show 14880/5 = 2976 from by decide, show 14880/6 = 2480 from by decide, show 14880/7 = 2125 from by decide, show 14880/8 = 1860 from by decide, show 14880/9 = 1653 from by decide, show 14880/10 = 1488 from by decide]
    exact comparison_14880
  · rw [show 8000+40*173 = 14920 from by decide]
    simp only [Row, show 14920+40 = 14960 from by decide, show 14920/2 = 7460 from by decide, show 14920/3 = 4973 from by decide, show 14920/4 = 3730 from by decide, show 14920/5 = 2984 from by decide, show 14920/6 = 2486 from by decide, show 14920/7 = 2131 from by decide, show 14920/8 = 1865 from by decide, show 14920/9 = 1657 from by decide, show 14920/10 = 1492 from by decide]
    exact comparison_14920
  · rw [show 8000+40*174 = 14960 from by decide]
    simp only [Row, show 14960+40 = 15000 from by decide, show 14960/2 = 7480 from by decide, show 14960/3 = 4986 from by decide, show 14960/4 = 3740 from by decide, show 14960/5 = 2992 from by decide, show 14960/6 = 2493 from by decide, show 14960/7 = 2137 from by decide, show 14960/8 = 1870 from by decide, show 14960/9 = 1662 from by decide, show 14960/10 = 1496 from by decide]
    exact comparison_14960
  · rw [show 8000+40*175 = 15000 from by decide]
    simp only [Row, show 15000+40 = 15040 from by decide, show 15000/2 = 7500 from by decide, show 15000/3 = 5000 from by decide, show 15000/4 = 3750 from by decide, show 15000/5 = 3000 from by decide, show 15000/6 = 2500 from by decide, show 15000/7 = 2142 from by decide, show 15000/8 = 1875 from by decide, show 15000/9 = 1666 from by decide, show 15000/10 = 1500 from by decide]
    exact comparison_15000
  · rw [show 8000+40*176 = 15040 from by decide]
    simp only [Row, show 15040+40 = 15080 from by decide, show 15040/2 = 7520 from by decide, show 15040/3 = 5013 from by decide, show 15040/4 = 3760 from by decide, show 15040/5 = 3008 from by decide, show 15040/6 = 2506 from by decide, show 15040/7 = 2148 from by decide, show 15040/8 = 1880 from by decide, show 15040/9 = 1671 from by decide, show 15040/10 = 1504 from by decide]
    exact comparison_15040
  · rw [show 8000+40*177 = 15080 from by decide]
    simp only [Row, show 15080+40 = 15120 from by decide, show 15080/2 = 7540 from by decide, show 15080/3 = 5026 from by decide, show 15080/4 = 3770 from by decide, show 15080/5 = 3016 from by decide, show 15080/6 = 2513 from by decide, show 15080/7 = 2154 from by decide, show 15080/8 = 1885 from by decide, show 15080/9 = 1675 from by decide, show 15080/10 = 1508 from by decide]
    exact comparison_15080
  · rw [show 8000+40*178 = 15120 from by decide]
    simp only [Row, show 15120+40 = 15160 from by decide, show 15120/2 = 7560 from by decide, show 15120/3 = 5040 from by decide, show 15120/4 = 3780 from by decide, show 15120/5 = 3024 from by decide, show 15120/6 = 2520 from by decide, show 15120/7 = 2160 from by decide, show 15120/8 = 1890 from by decide, show 15120/9 = 1680 from by decide, show 15120/10 = 1512 from by decide]
    exact comparison_15120
  · rw [show 8000+40*179 = 15160 from by decide]
    simp only [Row, show 15160+40 = 15200 from by decide, show 15160/2 = 7580 from by decide, show 15160/3 = 5053 from by decide, show 15160/4 = 3790 from by decide, show 15160/5 = 3032 from by decide, show 15160/6 = 2526 from by decide, show 15160/7 = 2165 from by decide, show 15160/8 = 1895 from by decide, show 15160/9 = 1684 from by decide, show 15160/10 = 1516 from by decide]
    exact comparison_15160
  · rw [show 8000+40*180 = 15200 from by decide]
    simp only [Row, show 15200+40 = 15240 from by decide, show 15200/2 = 7600 from by decide, show 15200/3 = 5066 from by decide, show 15200/4 = 3800 from by decide, show 15200/5 = 3040 from by decide, show 15200/6 = 2533 from by decide, show 15200/7 = 2171 from by decide, show 15200/8 = 1900 from by decide, show 15200/9 = 1688 from by decide, show 15200/10 = 1520 from by decide]
    exact comparison_15200
  · rw [show 8000+40*181 = 15240 from by decide]
    simp only [Row, show 15240+40 = 15280 from by decide, show 15240/2 = 7620 from by decide, show 15240/3 = 5080 from by decide, show 15240/4 = 3810 from by decide, show 15240/5 = 3048 from by decide, show 15240/6 = 2540 from by decide, show 15240/7 = 2177 from by decide, show 15240/8 = 1905 from by decide, show 15240/9 = 1693 from by decide, show 15240/10 = 1524 from by decide]
    exact comparison_15240
  · rw [show 8000+40*182 = 15280 from by decide]
    simp only [Row, show 15280+40 = 15320 from by decide, show 15280/2 = 7640 from by decide, show 15280/3 = 5093 from by decide, show 15280/4 = 3820 from by decide, show 15280/5 = 3056 from by decide, show 15280/6 = 2546 from by decide, show 15280/7 = 2182 from by decide, show 15280/8 = 1910 from by decide, show 15280/9 = 1697 from by decide, show 15280/10 = 1528 from by decide]
    exact comparison_15280
  · rw [show 8000+40*183 = 15320 from by decide]
    simp only [Row, show 15320+40 = 15360 from by decide, show 15320/2 = 7660 from by decide, show 15320/3 = 5106 from by decide, show 15320/4 = 3830 from by decide, show 15320/5 = 3064 from by decide, show 15320/6 = 2553 from by decide, show 15320/7 = 2188 from by decide, show 15320/8 = 1915 from by decide, show 15320/9 = 1702 from by decide, show 15320/10 = 1532 from by decide]
    exact comparison_15320
  · rw [show 8000+40*184 = 15360 from by decide]
    simp only [Row, show 15360+40 = 15400 from by decide, show 15360/2 = 7680 from by decide, show 15360/3 = 5120 from by decide, show 15360/4 = 3840 from by decide, show 15360/5 = 3072 from by decide, show 15360/6 = 2560 from by decide, show 15360/7 = 2194 from by decide, show 15360/8 = 1920 from by decide, show 15360/9 = 1706 from by decide, show 15360/10 = 1536 from by decide]
    exact comparison_15360
  · rw [show 8000+40*185 = 15400 from by decide]
    simp only [Row, show 15400+40 = 15440 from by decide, show 15400/2 = 7700 from by decide, show 15400/3 = 5133 from by decide, show 15400/4 = 3850 from by decide, show 15400/5 = 3080 from by decide, show 15400/6 = 2566 from by decide, show 15400/7 = 2200 from by decide, show 15400/8 = 1925 from by decide, show 15400/9 = 1711 from by decide, show 15400/10 = 1540 from by decide]
    exact comparison_15400
  · rw [show 8000+40*186 = 15440 from by decide]
    simp only [Row, show 15440+40 = 15480 from by decide, show 15440/2 = 7720 from by decide, show 15440/3 = 5146 from by decide, show 15440/4 = 3860 from by decide, show 15440/5 = 3088 from by decide, show 15440/6 = 2573 from by decide, show 15440/7 = 2205 from by decide, show 15440/8 = 1930 from by decide, show 15440/9 = 1715 from by decide, show 15440/10 = 1544 from by decide]
    exact comparison_15440
  · rw [show 8000+40*187 = 15480 from by decide]
    simp only [Row, show 15480+40 = 15520 from by decide, show 15480/2 = 7740 from by decide, show 15480/3 = 5160 from by decide, show 15480/4 = 3870 from by decide, show 15480/5 = 3096 from by decide, show 15480/6 = 2580 from by decide, show 15480/7 = 2211 from by decide, show 15480/8 = 1935 from by decide, show 15480/9 = 1720 from by decide, show 15480/10 = 1548 from by decide]
    exact comparison_15480
  · rw [show 8000+40*188 = 15520 from by decide]
    simp only [Row, show 15520+40 = 15560 from by decide, show 15520/2 = 7760 from by decide, show 15520/3 = 5173 from by decide, show 15520/4 = 3880 from by decide, show 15520/5 = 3104 from by decide, show 15520/6 = 2586 from by decide, show 15520/7 = 2217 from by decide, show 15520/8 = 1940 from by decide, show 15520/9 = 1724 from by decide, show 15520/10 = 1552 from by decide]
    exact comparison_15520
  · rw [show 8000+40*189 = 15560 from by decide]
    simp only [Row, show 15560+40 = 15600 from by decide, show 15560/2 = 7780 from by decide, show 15560/3 = 5186 from by decide, show 15560/4 = 3890 from by decide, show 15560/5 = 3112 from by decide, show 15560/6 = 2593 from by decide, show 15560/7 = 2222 from by decide, show 15560/8 = 1945 from by decide, show 15560/9 = 1728 from by decide, show 15560/10 = 1556 from by decide]
    exact comparison_15560
  · rw [show 8000+40*190 = 15600 from by decide]
    simp only [Row, show 15600+40 = 15640 from by decide, show 15600/2 = 7800 from by decide, show 15600/3 = 5200 from by decide, show 15600/4 = 3900 from by decide, show 15600/5 = 3120 from by decide, show 15600/6 = 2600 from by decide, show 15600/7 = 2228 from by decide, show 15600/8 = 1950 from by decide, show 15600/9 = 1733 from by decide, show 15600/10 = 1560 from by decide]
    exact comparison_15600
  · rw [show 8000+40*191 = 15640 from by decide]
    simp only [Row, show 15640+40 = 15680 from by decide, show 15640/2 = 7820 from by decide, show 15640/3 = 5213 from by decide, show 15640/4 = 3910 from by decide, show 15640/5 = 3128 from by decide, show 15640/6 = 2606 from by decide, show 15640/7 = 2234 from by decide, show 15640/8 = 1955 from by decide, show 15640/9 = 1737 from by decide, show 15640/10 = 1564 from by decide]
    exact comparison_15640
  · rw [show 8000+40*192 = 15680 from by decide]
    simp only [Row, show 15680+40 = 15720 from by decide, show 15680/2 = 7840 from by decide, show 15680/3 = 5226 from by decide, show 15680/4 = 3920 from by decide, show 15680/5 = 3136 from by decide, show 15680/6 = 2613 from by decide, show 15680/7 = 2240 from by decide, show 15680/8 = 1960 from by decide, show 15680/9 = 1742 from by decide, show 15680/10 = 1568 from by decide]
    exact comparison_15680
  · rw [show 8000+40*193 = 15720 from by decide]
    simp only [Row, show 15720+40 = 15760 from by decide, show 15720/2 = 7860 from by decide, show 15720/3 = 5240 from by decide, show 15720/4 = 3930 from by decide, show 15720/5 = 3144 from by decide, show 15720/6 = 2620 from by decide, show 15720/7 = 2245 from by decide, show 15720/8 = 1965 from by decide, show 15720/9 = 1746 from by decide, show 15720/10 = 1572 from by decide]
    exact comparison_15720
  · rw [show 8000+40*194 = 15760 from by decide]
    simp only [Row, show 15760+40 = 15800 from by decide, show 15760/2 = 7880 from by decide, show 15760/3 = 5253 from by decide, show 15760/4 = 3940 from by decide, show 15760/5 = 3152 from by decide, show 15760/6 = 2626 from by decide, show 15760/7 = 2251 from by decide, show 15760/8 = 1970 from by decide, show 15760/9 = 1751 from by decide, show 15760/10 = 1576 from by decide]
    exact comparison_15760
  · rw [show 8000+40*195 = 15800 from by decide]
    simp only [Row, show 15800+40 = 15840 from by decide, show 15800/2 = 7900 from by decide, show 15800/3 = 5266 from by decide, show 15800/4 = 3950 from by decide, show 15800/5 = 3160 from by decide, show 15800/6 = 2633 from by decide, show 15800/7 = 2257 from by decide, show 15800/8 = 1975 from by decide, show 15800/9 = 1755 from by decide, show 15800/10 = 1580 from by decide]
    exact comparison_15800
  · rw [show 8000+40*196 = 15840 from by decide]
    simp only [Row, show 15840+40 = 15880 from by decide, show 15840/2 = 7920 from by decide, show 15840/3 = 5280 from by decide, show 15840/4 = 3960 from by decide, show 15840/5 = 3168 from by decide, show 15840/6 = 2640 from by decide, show 15840/7 = 2262 from by decide, show 15840/8 = 1980 from by decide, show 15840/9 = 1760 from by decide, show 15840/10 = 1584 from by decide]
    exact comparison_15840
  · rw [show 8000+40*197 = 15880 from by decide]
    simp only [Row, show 15880+40 = 15920 from by decide, show 15880/2 = 7940 from by decide, show 15880/3 = 5293 from by decide, show 15880/4 = 3970 from by decide, show 15880/5 = 3176 from by decide, show 15880/6 = 2646 from by decide, show 15880/7 = 2268 from by decide, show 15880/8 = 1985 from by decide, show 15880/9 = 1764 from by decide, show 15880/10 = 1588 from by decide]
    exact comparison_15880
  · rw [show 8000+40*198 = 15920 from by decide]
    simp only [Row, show 15920+40 = 15960 from by decide, show 15920/2 = 7960 from by decide, show 15920/3 = 5306 from by decide, show 15920/4 = 3980 from by decide, show 15920/5 = 3184 from by decide, show 15920/6 = 2653 from by decide, show 15920/7 = 2274 from by decide, show 15920/8 = 1990 from by decide, show 15920/9 = 1768 from by decide, show 15920/10 = 1592 from by decide]
    exact comparison_15920
  · rw [show 8000+40*199 = 15960 from by decide]
    simp only [Row, show 15960+40 = 16000 from by decide, show 15960/2 = 7980 from by decide, show 15960/3 = 5320 from by decide, show 15960/4 = 3990 from by decide, show 15960/5 = 3192 from by decide, show 15960/6 = 2660 from by decide, show 15960/7 = 2280 from by decide, show 15960/8 = 1995 from by decide, show 15960/9 = 1773 from by decide, show 15960/10 = 1596 from by decide]
    exact comparison_15960

private theorem rowGroup_200 (k : ℕ) (h1 : 200 ≤ k) (h2 : k < 250) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*200 = 16000 from by decide]
    simp only [Row, show 16000+40 = 16040 from by decide, show 16000/2 = 8000 from by decide, show 16000/3 = 5333 from by decide, show 16000/4 = 4000 from by decide, show 16000/5 = 3200 from by decide, show 16000/6 = 2666 from by decide, show 16000/7 = 2285 from by decide, show 16000/8 = 2000 from by decide, show 16000/9 = 1777 from by decide, show 16000/10 = 1600 from by decide]
    exact comparison_16000
  · rw [show 8000+40*201 = 16040 from by decide]
    simp only [Row, show 16040+40 = 16080 from by decide, show 16040/2 = 8020 from by decide, show 16040/3 = 5346 from by decide, show 16040/4 = 4010 from by decide, show 16040/5 = 3208 from by decide, show 16040/6 = 2673 from by decide, show 16040/7 = 2291 from by decide, show 16040/8 = 2005 from by decide, show 16040/9 = 1782 from by decide, show 16040/10 = 1604 from by decide]
    exact comparison_16040
  · rw [show 8000+40*202 = 16080 from by decide]
    simp only [Row, show 16080+40 = 16120 from by decide, show 16080/2 = 8040 from by decide, show 16080/3 = 5360 from by decide, show 16080/4 = 4020 from by decide, show 16080/5 = 3216 from by decide, show 16080/6 = 2680 from by decide, show 16080/7 = 2297 from by decide, show 16080/8 = 2010 from by decide, show 16080/9 = 1786 from by decide, show 16080/10 = 1608 from by decide]
    exact comparison_16080
  · rw [show 8000+40*203 = 16120 from by decide]
    simp only [Row, show 16120+40 = 16160 from by decide, show 16120/2 = 8060 from by decide, show 16120/3 = 5373 from by decide, show 16120/4 = 4030 from by decide, show 16120/5 = 3224 from by decide, show 16120/6 = 2686 from by decide, show 16120/7 = 2302 from by decide, show 16120/8 = 2015 from by decide, show 16120/9 = 1791 from by decide, show 16120/10 = 1612 from by decide]
    exact comparison_16120
  · rw [show 8000+40*204 = 16160 from by decide]
    simp only [Row, show 16160+40 = 16200 from by decide, show 16160/2 = 8080 from by decide, show 16160/3 = 5386 from by decide, show 16160/4 = 4040 from by decide, show 16160/5 = 3232 from by decide, show 16160/6 = 2693 from by decide, show 16160/7 = 2308 from by decide, show 16160/8 = 2020 from by decide, show 16160/9 = 1795 from by decide, show 16160/10 = 1616 from by decide]
    exact comparison_16160
  · rw [show 8000+40*205 = 16200 from by decide]
    simp only [Row, show 16200+40 = 16240 from by decide, show 16200/2 = 8100 from by decide, show 16200/3 = 5400 from by decide, show 16200/4 = 4050 from by decide, show 16200/5 = 3240 from by decide, show 16200/6 = 2700 from by decide, show 16200/7 = 2314 from by decide, show 16200/8 = 2025 from by decide, show 16200/9 = 1800 from by decide, show 16200/10 = 1620 from by decide]
    exact comparison_16200
  · rw [show 8000+40*206 = 16240 from by decide]
    simp only [Row, show 16240+40 = 16280 from by decide, show 16240/2 = 8120 from by decide, show 16240/3 = 5413 from by decide, show 16240/4 = 4060 from by decide, show 16240/5 = 3248 from by decide, show 16240/6 = 2706 from by decide, show 16240/7 = 2320 from by decide, show 16240/8 = 2030 from by decide, show 16240/9 = 1804 from by decide, show 16240/10 = 1624 from by decide]
    exact comparison_16240
  · rw [show 8000+40*207 = 16280 from by decide]
    simp only [Row, show 16280+40 = 16320 from by decide, show 16280/2 = 8140 from by decide, show 16280/3 = 5426 from by decide, show 16280/4 = 4070 from by decide, show 16280/5 = 3256 from by decide, show 16280/6 = 2713 from by decide, show 16280/7 = 2325 from by decide, show 16280/8 = 2035 from by decide, show 16280/9 = 1808 from by decide, show 16280/10 = 1628 from by decide]
    exact comparison_16280
  · rw [show 8000+40*208 = 16320 from by decide]
    simp only [Row, show 16320+40 = 16360 from by decide, show 16320/2 = 8160 from by decide, show 16320/3 = 5440 from by decide, show 16320/4 = 4080 from by decide, show 16320/5 = 3264 from by decide, show 16320/6 = 2720 from by decide, show 16320/7 = 2331 from by decide, show 16320/8 = 2040 from by decide, show 16320/9 = 1813 from by decide, show 16320/10 = 1632 from by decide]
    exact comparison_16320
  · rw [show 8000+40*209 = 16360 from by decide]
    simp only [Row, show 16360+40 = 16400 from by decide, show 16360/2 = 8180 from by decide, show 16360/3 = 5453 from by decide, show 16360/4 = 4090 from by decide, show 16360/5 = 3272 from by decide, show 16360/6 = 2726 from by decide, show 16360/7 = 2337 from by decide, show 16360/8 = 2045 from by decide, show 16360/9 = 1817 from by decide, show 16360/10 = 1636 from by decide]
    exact comparison_16360
  · rw [show 8000+40*210 = 16400 from by decide]
    simp only [Row, show 16400+40 = 16440 from by decide, show 16400/2 = 8200 from by decide, show 16400/3 = 5466 from by decide, show 16400/4 = 4100 from by decide, show 16400/5 = 3280 from by decide, show 16400/6 = 2733 from by decide, show 16400/7 = 2342 from by decide, show 16400/8 = 2050 from by decide, show 16400/9 = 1822 from by decide, show 16400/10 = 1640 from by decide]
    exact comparison_16400
  · rw [show 8000+40*211 = 16440 from by decide]
    simp only [Row, show 16440+40 = 16480 from by decide, show 16440/2 = 8220 from by decide, show 16440/3 = 5480 from by decide, show 16440/4 = 4110 from by decide, show 16440/5 = 3288 from by decide, show 16440/6 = 2740 from by decide, show 16440/7 = 2348 from by decide, show 16440/8 = 2055 from by decide, show 16440/9 = 1826 from by decide, show 16440/10 = 1644 from by decide]
    exact comparison_16440
  · rw [show 8000+40*212 = 16480 from by decide]
    simp only [Row, show 16480+40 = 16520 from by decide, show 16480/2 = 8240 from by decide, show 16480/3 = 5493 from by decide, show 16480/4 = 4120 from by decide, show 16480/5 = 3296 from by decide, show 16480/6 = 2746 from by decide, show 16480/7 = 2354 from by decide, show 16480/8 = 2060 from by decide, show 16480/9 = 1831 from by decide, show 16480/10 = 1648 from by decide]
    exact comparison_16480
  · rw [show 8000+40*213 = 16520 from by decide]
    simp only [Row, show 16520+40 = 16560 from by decide, show 16520/2 = 8260 from by decide, show 16520/3 = 5506 from by decide, show 16520/4 = 4130 from by decide, show 16520/5 = 3304 from by decide, show 16520/6 = 2753 from by decide, show 16520/7 = 2360 from by decide, show 16520/8 = 2065 from by decide, show 16520/9 = 1835 from by decide, show 16520/10 = 1652 from by decide]
    exact comparison_16520
  · rw [show 8000+40*214 = 16560 from by decide]
    simp only [Row, show 16560+40 = 16600 from by decide, show 16560/2 = 8280 from by decide, show 16560/3 = 5520 from by decide, show 16560/4 = 4140 from by decide, show 16560/5 = 3312 from by decide, show 16560/6 = 2760 from by decide, show 16560/7 = 2365 from by decide, show 16560/8 = 2070 from by decide, show 16560/9 = 1840 from by decide, show 16560/10 = 1656 from by decide]
    exact comparison_16560
  · rw [show 8000+40*215 = 16600 from by decide]
    simp only [Row, show 16600+40 = 16640 from by decide, show 16600/2 = 8300 from by decide, show 16600/3 = 5533 from by decide, show 16600/4 = 4150 from by decide, show 16600/5 = 3320 from by decide, show 16600/6 = 2766 from by decide, show 16600/7 = 2371 from by decide, show 16600/8 = 2075 from by decide, show 16600/9 = 1844 from by decide, show 16600/10 = 1660 from by decide]
    exact comparison_16600
  · rw [show 8000+40*216 = 16640 from by decide]
    simp only [Row, show 16640+40 = 16680 from by decide, show 16640/2 = 8320 from by decide, show 16640/3 = 5546 from by decide, show 16640/4 = 4160 from by decide, show 16640/5 = 3328 from by decide, show 16640/6 = 2773 from by decide, show 16640/7 = 2377 from by decide, show 16640/8 = 2080 from by decide, show 16640/9 = 1848 from by decide, show 16640/10 = 1664 from by decide]
    exact comparison_16640
  · rw [show 8000+40*217 = 16680 from by decide]
    simp only [Row, show 16680+40 = 16720 from by decide, show 16680/2 = 8340 from by decide, show 16680/3 = 5560 from by decide, show 16680/4 = 4170 from by decide, show 16680/5 = 3336 from by decide, show 16680/6 = 2780 from by decide, show 16680/7 = 2382 from by decide, show 16680/8 = 2085 from by decide, show 16680/9 = 1853 from by decide, show 16680/10 = 1668 from by decide]
    exact comparison_16680
  · rw [show 8000+40*218 = 16720 from by decide]
    simp only [Row, show 16720+40 = 16760 from by decide, show 16720/2 = 8360 from by decide, show 16720/3 = 5573 from by decide, show 16720/4 = 4180 from by decide, show 16720/5 = 3344 from by decide, show 16720/6 = 2786 from by decide, show 16720/7 = 2388 from by decide, show 16720/8 = 2090 from by decide, show 16720/9 = 1857 from by decide, show 16720/10 = 1672 from by decide]
    exact comparison_16720
  · rw [show 8000+40*219 = 16760 from by decide]
    simp only [Row, show 16760+40 = 16800 from by decide, show 16760/2 = 8380 from by decide, show 16760/3 = 5586 from by decide, show 16760/4 = 4190 from by decide, show 16760/5 = 3352 from by decide, show 16760/6 = 2793 from by decide, show 16760/7 = 2394 from by decide, show 16760/8 = 2095 from by decide, show 16760/9 = 1862 from by decide, show 16760/10 = 1676 from by decide]
    exact comparison_16760
  · rw [show 8000+40*220 = 16800 from by decide]
    simp only [Row, show 16800+40 = 16840 from by decide, show 16800/2 = 8400 from by decide, show 16800/3 = 5600 from by decide, show 16800/4 = 4200 from by decide, show 16800/5 = 3360 from by decide, show 16800/6 = 2800 from by decide, show 16800/7 = 2400 from by decide, show 16800/8 = 2100 from by decide, show 16800/9 = 1866 from by decide, show 16800/10 = 1680 from by decide]
    exact comparison_16800
  · rw [show 8000+40*221 = 16840 from by decide]
    simp only [Row, show 16840+40 = 16880 from by decide, show 16840/2 = 8420 from by decide, show 16840/3 = 5613 from by decide, show 16840/4 = 4210 from by decide, show 16840/5 = 3368 from by decide, show 16840/6 = 2806 from by decide, show 16840/7 = 2405 from by decide, show 16840/8 = 2105 from by decide, show 16840/9 = 1871 from by decide, show 16840/10 = 1684 from by decide]
    exact comparison_16840
  · rw [show 8000+40*222 = 16880 from by decide]
    simp only [Row, show 16880+40 = 16920 from by decide, show 16880/2 = 8440 from by decide, show 16880/3 = 5626 from by decide, show 16880/4 = 4220 from by decide, show 16880/5 = 3376 from by decide, show 16880/6 = 2813 from by decide, show 16880/7 = 2411 from by decide, show 16880/8 = 2110 from by decide, show 16880/9 = 1875 from by decide, show 16880/10 = 1688 from by decide]
    exact comparison_16880
  · rw [show 8000+40*223 = 16920 from by decide]
    simp only [Row, show 16920+40 = 16960 from by decide, show 16920/2 = 8460 from by decide, show 16920/3 = 5640 from by decide, show 16920/4 = 4230 from by decide, show 16920/5 = 3384 from by decide, show 16920/6 = 2820 from by decide, show 16920/7 = 2417 from by decide, show 16920/8 = 2115 from by decide, show 16920/9 = 1880 from by decide, show 16920/10 = 1692 from by decide]
    exact comparison_16920
  · rw [show 8000+40*224 = 16960 from by decide]
    simp only [Row, show 16960+40 = 17000 from by decide, show 16960/2 = 8480 from by decide, show 16960/3 = 5653 from by decide, show 16960/4 = 4240 from by decide, show 16960/5 = 3392 from by decide, show 16960/6 = 2826 from by decide, show 16960/7 = 2422 from by decide, show 16960/8 = 2120 from by decide, show 16960/9 = 1884 from by decide, show 16960/10 = 1696 from by decide]
    exact comparison_16960
  · rw [show 8000+40*225 = 17000 from by decide]
    simp only [Row, show 17000+40 = 17040 from by decide, show 17000/2 = 8500 from by decide, show 17000/3 = 5666 from by decide, show 17000/4 = 4250 from by decide, show 17000/5 = 3400 from by decide, show 17000/6 = 2833 from by decide, show 17000/7 = 2428 from by decide, show 17000/8 = 2125 from by decide, show 17000/9 = 1888 from by decide, show 17000/10 = 1700 from by decide]
    exact comparison_17000
  · rw [show 8000+40*226 = 17040 from by decide]
    simp only [Row, show 17040+40 = 17080 from by decide, show 17040/2 = 8520 from by decide, show 17040/3 = 5680 from by decide, show 17040/4 = 4260 from by decide, show 17040/5 = 3408 from by decide, show 17040/6 = 2840 from by decide, show 17040/7 = 2434 from by decide, show 17040/8 = 2130 from by decide, show 17040/9 = 1893 from by decide, show 17040/10 = 1704 from by decide]
    exact comparison_17040
  · rw [show 8000+40*227 = 17080 from by decide]
    simp only [Row, show 17080+40 = 17120 from by decide, show 17080/2 = 8540 from by decide, show 17080/3 = 5693 from by decide, show 17080/4 = 4270 from by decide, show 17080/5 = 3416 from by decide, show 17080/6 = 2846 from by decide, show 17080/7 = 2440 from by decide, show 17080/8 = 2135 from by decide, show 17080/9 = 1897 from by decide, show 17080/10 = 1708 from by decide]
    exact comparison_17080
  · rw [show 8000+40*228 = 17120 from by decide]
    simp only [Row, show 17120+40 = 17160 from by decide, show 17120/2 = 8560 from by decide, show 17120/3 = 5706 from by decide, show 17120/4 = 4280 from by decide, show 17120/5 = 3424 from by decide, show 17120/6 = 2853 from by decide, show 17120/7 = 2445 from by decide, show 17120/8 = 2140 from by decide, show 17120/9 = 1902 from by decide, show 17120/10 = 1712 from by decide]
    exact comparison_17120
  · rw [show 8000+40*229 = 17160 from by decide]
    simp only [Row, show 17160+40 = 17200 from by decide, show 17160/2 = 8580 from by decide, show 17160/3 = 5720 from by decide, show 17160/4 = 4290 from by decide, show 17160/5 = 3432 from by decide, show 17160/6 = 2860 from by decide, show 17160/7 = 2451 from by decide, show 17160/8 = 2145 from by decide, show 17160/9 = 1906 from by decide, show 17160/10 = 1716 from by decide]
    exact comparison_17160
  · rw [show 8000+40*230 = 17200 from by decide]
    simp only [Row, show 17200+40 = 17240 from by decide, show 17200/2 = 8600 from by decide, show 17200/3 = 5733 from by decide, show 17200/4 = 4300 from by decide, show 17200/5 = 3440 from by decide, show 17200/6 = 2866 from by decide, show 17200/7 = 2457 from by decide, show 17200/8 = 2150 from by decide, show 17200/9 = 1911 from by decide, show 17200/10 = 1720 from by decide]
    exact comparison_17200
  · rw [show 8000+40*231 = 17240 from by decide]
    simp only [Row, show 17240+40 = 17280 from by decide, show 17240/2 = 8620 from by decide, show 17240/3 = 5746 from by decide, show 17240/4 = 4310 from by decide, show 17240/5 = 3448 from by decide, show 17240/6 = 2873 from by decide, show 17240/7 = 2462 from by decide, show 17240/8 = 2155 from by decide, show 17240/9 = 1915 from by decide, show 17240/10 = 1724 from by decide]
    exact comparison_17240
  · rw [show 8000+40*232 = 17280 from by decide]
    simp only [Row, show 17280+40 = 17320 from by decide, show 17280/2 = 8640 from by decide, show 17280/3 = 5760 from by decide, show 17280/4 = 4320 from by decide, show 17280/5 = 3456 from by decide, show 17280/6 = 2880 from by decide, show 17280/7 = 2468 from by decide, show 17280/8 = 2160 from by decide, show 17280/9 = 1920 from by decide, show 17280/10 = 1728 from by decide]
    exact comparison_17280
  · rw [show 8000+40*233 = 17320 from by decide]
    simp only [Row, show 17320+40 = 17360 from by decide, show 17320/2 = 8660 from by decide, show 17320/3 = 5773 from by decide, show 17320/4 = 4330 from by decide, show 17320/5 = 3464 from by decide, show 17320/6 = 2886 from by decide, show 17320/7 = 2474 from by decide, show 17320/8 = 2165 from by decide, show 17320/9 = 1924 from by decide, show 17320/10 = 1732 from by decide]
    exact comparison_17320
  · rw [show 8000+40*234 = 17360 from by decide]
    simp only [Row, show 17360+40 = 17400 from by decide, show 17360/2 = 8680 from by decide, show 17360/3 = 5786 from by decide, show 17360/4 = 4340 from by decide, show 17360/5 = 3472 from by decide, show 17360/6 = 2893 from by decide, show 17360/7 = 2480 from by decide, show 17360/8 = 2170 from by decide, show 17360/9 = 1928 from by decide, show 17360/10 = 1736 from by decide]
    exact comparison_17360
  · rw [show 8000+40*235 = 17400 from by decide]
    simp only [Row, show 17400+40 = 17440 from by decide, show 17400/2 = 8700 from by decide, show 17400/3 = 5800 from by decide, show 17400/4 = 4350 from by decide, show 17400/5 = 3480 from by decide, show 17400/6 = 2900 from by decide, show 17400/7 = 2485 from by decide, show 17400/8 = 2175 from by decide, show 17400/9 = 1933 from by decide, show 17400/10 = 1740 from by decide]
    exact comparison_17400
  · rw [show 8000+40*236 = 17440 from by decide]
    simp only [Row, show 17440+40 = 17480 from by decide, show 17440/2 = 8720 from by decide, show 17440/3 = 5813 from by decide, show 17440/4 = 4360 from by decide, show 17440/5 = 3488 from by decide, show 17440/6 = 2906 from by decide, show 17440/7 = 2491 from by decide, show 17440/8 = 2180 from by decide, show 17440/9 = 1937 from by decide, show 17440/10 = 1744 from by decide]
    exact comparison_17440
  · rw [show 8000+40*237 = 17480 from by decide]
    simp only [Row, show 17480+40 = 17520 from by decide, show 17480/2 = 8740 from by decide, show 17480/3 = 5826 from by decide, show 17480/4 = 4370 from by decide, show 17480/5 = 3496 from by decide, show 17480/6 = 2913 from by decide, show 17480/7 = 2497 from by decide, show 17480/8 = 2185 from by decide, show 17480/9 = 1942 from by decide, show 17480/10 = 1748 from by decide]
    exact comparison_17480
  · rw [show 8000+40*238 = 17520 from by decide]
    simp only [Row, show 17520+40 = 17560 from by decide, show 17520/2 = 8760 from by decide, show 17520/3 = 5840 from by decide, show 17520/4 = 4380 from by decide, show 17520/5 = 3504 from by decide, show 17520/6 = 2920 from by decide, show 17520/7 = 2502 from by decide, show 17520/8 = 2190 from by decide, show 17520/9 = 1946 from by decide, show 17520/10 = 1752 from by decide]
    exact comparison_17520
  · rw [show 8000+40*239 = 17560 from by decide]
    simp only [Row, show 17560+40 = 17600 from by decide, show 17560/2 = 8780 from by decide, show 17560/3 = 5853 from by decide, show 17560/4 = 4390 from by decide, show 17560/5 = 3512 from by decide, show 17560/6 = 2926 from by decide, show 17560/7 = 2508 from by decide, show 17560/8 = 2195 from by decide, show 17560/9 = 1951 from by decide, show 17560/10 = 1756 from by decide]
    exact comparison_17560
  · rw [show 8000+40*240 = 17600 from by decide]
    simp only [Row, show 17600+40 = 17640 from by decide, show 17600/2 = 8800 from by decide, show 17600/3 = 5866 from by decide, show 17600/4 = 4400 from by decide, show 17600/5 = 3520 from by decide, show 17600/6 = 2933 from by decide, show 17600/7 = 2514 from by decide, show 17600/8 = 2200 from by decide, show 17600/9 = 1955 from by decide, show 17600/10 = 1760 from by decide]
    exact comparison_17600
  · rw [show 8000+40*241 = 17640 from by decide]
    simp only [Row, show 17640+40 = 17680 from by decide, show 17640/2 = 8820 from by decide, show 17640/3 = 5880 from by decide, show 17640/4 = 4410 from by decide, show 17640/5 = 3528 from by decide, show 17640/6 = 2940 from by decide, show 17640/7 = 2520 from by decide, show 17640/8 = 2205 from by decide, show 17640/9 = 1960 from by decide, show 17640/10 = 1764 from by decide]
    exact comparison_17640
  · rw [show 8000+40*242 = 17680 from by decide]
    simp only [Row, show 17680+40 = 17720 from by decide, show 17680/2 = 8840 from by decide, show 17680/3 = 5893 from by decide, show 17680/4 = 4420 from by decide, show 17680/5 = 3536 from by decide, show 17680/6 = 2946 from by decide, show 17680/7 = 2525 from by decide, show 17680/8 = 2210 from by decide, show 17680/9 = 1964 from by decide, show 17680/10 = 1768 from by decide]
    exact comparison_17680
  · rw [show 8000+40*243 = 17720 from by decide]
    simp only [Row, show 17720+40 = 17760 from by decide, show 17720/2 = 8860 from by decide, show 17720/3 = 5906 from by decide, show 17720/4 = 4430 from by decide, show 17720/5 = 3544 from by decide, show 17720/6 = 2953 from by decide, show 17720/7 = 2531 from by decide, show 17720/8 = 2215 from by decide, show 17720/9 = 1968 from by decide, show 17720/10 = 1772 from by decide]
    exact comparison_17720
  · rw [show 8000+40*244 = 17760 from by decide]
    simp only [Row, show 17760+40 = 17800 from by decide, show 17760/2 = 8880 from by decide, show 17760/3 = 5920 from by decide, show 17760/4 = 4440 from by decide, show 17760/5 = 3552 from by decide, show 17760/6 = 2960 from by decide, show 17760/7 = 2537 from by decide, show 17760/8 = 2220 from by decide, show 17760/9 = 1973 from by decide, show 17760/10 = 1776 from by decide]
    exact comparison_17760
  · rw [show 8000+40*245 = 17800 from by decide]
    simp only [Row, show 17800+40 = 17840 from by decide, show 17800/2 = 8900 from by decide, show 17800/3 = 5933 from by decide, show 17800/4 = 4450 from by decide, show 17800/5 = 3560 from by decide, show 17800/6 = 2966 from by decide, show 17800/7 = 2542 from by decide, show 17800/8 = 2225 from by decide, show 17800/9 = 1977 from by decide, show 17800/10 = 1780 from by decide]
    exact comparison_17800
  · rw [show 8000+40*246 = 17840 from by decide]
    simp only [Row, show 17840+40 = 17880 from by decide, show 17840/2 = 8920 from by decide, show 17840/3 = 5946 from by decide, show 17840/4 = 4460 from by decide, show 17840/5 = 3568 from by decide, show 17840/6 = 2973 from by decide, show 17840/7 = 2548 from by decide, show 17840/8 = 2230 from by decide, show 17840/9 = 1982 from by decide, show 17840/10 = 1784 from by decide]
    exact comparison_17840
  · rw [show 8000+40*247 = 17880 from by decide]
    simp only [Row, show 17880+40 = 17920 from by decide, show 17880/2 = 8940 from by decide, show 17880/3 = 5960 from by decide, show 17880/4 = 4470 from by decide, show 17880/5 = 3576 from by decide, show 17880/6 = 2980 from by decide, show 17880/7 = 2554 from by decide, show 17880/8 = 2235 from by decide, show 17880/9 = 1986 from by decide, show 17880/10 = 1788 from by decide]
    exact comparison_17880
  · rw [show 8000+40*248 = 17920 from by decide]
    simp only [Row, show 17920+40 = 17960 from by decide, show 17920/2 = 8960 from by decide, show 17920/3 = 5973 from by decide, show 17920/4 = 4480 from by decide, show 17920/5 = 3584 from by decide, show 17920/6 = 2986 from by decide, show 17920/7 = 2560 from by decide, show 17920/8 = 2240 from by decide, show 17920/9 = 1991 from by decide, show 17920/10 = 1792 from by decide]
    exact comparison_17920
  · rw [show 8000+40*249 = 17960 from by decide]
    simp only [Row, show 17960+40 = 18000 from by decide, show 17960/2 = 8980 from by decide, show 17960/3 = 5986 from by decide, show 17960/4 = 4490 from by decide, show 17960/5 = 3592 from by decide, show 17960/6 = 2993 from by decide, show 17960/7 = 2565 from by decide, show 17960/8 = 2245 from by decide, show 17960/9 = 1995 from by decide, show 17960/10 = 1796 from by decide]
    exact comparison_17960

private theorem rowGroup_250 (k : ℕ) (h1 : 250 ≤ k) (h2 : k < 300) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*250 = 18000 from by decide]
    simp only [Row, show 18000+40 = 18040 from by decide, show 18000/2 = 9000 from by decide, show 18000/3 = 6000 from by decide, show 18000/4 = 4500 from by decide, show 18000/5 = 3600 from by decide, show 18000/6 = 3000 from by decide, show 18000/7 = 2571 from by decide, show 18000/8 = 2250 from by decide, show 18000/9 = 2000 from by decide, show 18000/10 = 1800 from by decide]
    exact comparison_18000
  · rw [show 8000+40*251 = 18040 from by decide]
    simp only [Row, show 18040+40 = 18080 from by decide, show 18040/2 = 9020 from by decide, show 18040/3 = 6013 from by decide, show 18040/4 = 4510 from by decide, show 18040/5 = 3608 from by decide, show 18040/6 = 3006 from by decide, show 18040/7 = 2577 from by decide, show 18040/8 = 2255 from by decide, show 18040/9 = 2004 from by decide, show 18040/10 = 1804 from by decide]
    exact comparison_18040
  · rw [show 8000+40*252 = 18080 from by decide]
    simp only [Row, show 18080+40 = 18120 from by decide, show 18080/2 = 9040 from by decide, show 18080/3 = 6026 from by decide, show 18080/4 = 4520 from by decide, show 18080/5 = 3616 from by decide, show 18080/6 = 3013 from by decide, show 18080/7 = 2582 from by decide, show 18080/8 = 2260 from by decide, show 18080/9 = 2008 from by decide, show 18080/10 = 1808 from by decide]
    exact comparison_18080
  · rw [show 8000+40*253 = 18120 from by decide]
    simp only [Row, show 18120+40 = 18160 from by decide, show 18120/2 = 9060 from by decide, show 18120/3 = 6040 from by decide, show 18120/4 = 4530 from by decide, show 18120/5 = 3624 from by decide, show 18120/6 = 3020 from by decide, show 18120/7 = 2588 from by decide, show 18120/8 = 2265 from by decide, show 18120/9 = 2013 from by decide, show 18120/10 = 1812 from by decide]
    exact comparison_18120
  · rw [show 8000+40*254 = 18160 from by decide]
    simp only [Row, show 18160+40 = 18200 from by decide, show 18160/2 = 9080 from by decide, show 18160/3 = 6053 from by decide, show 18160/4 = 4540 from by decide, show 18160/5 = 3632 from by decide, show 18160/6 = 3026 from by decide, show 18160/7 = 2594 from by decide, show 18160/8 = 2270 from by decide, show 18160/9 = 2017 from by decide, show 18160/10 = 1816 from by decide]
    exact comparison_18160
  · rw [show 8000+40*255 = 18200 from by decide]
    simp only [Row, show 18200+40 = 18240 from by decide, show 18200/2 = 9100 from by decide, show 18200/3 = 6066 from by decide, show 18200/4 = 4550 from by decide, show 18200/5 = 3640 from by decide, show 18200/6 = 3033 from by decide, show 18200/7 = 2600 from by decide, show 18200/8 = 2275 from by decide, show 18200/9 = 2022 from by decide, show 18200/10 = 1820 from by decide]
    exact comparison_18200
  · rw [show 8000+40*256 = 18240 from by decide]
    simp only [Row, show 18240+40 = 18280 from by decide, show 18240/2 = 9120 from by decide, show 18240/3 = 6080 from by decide, show 18240/4 = 4560 from by decide, show 18240/5 = 3648 from by decide, show 18240/6 = 3040 from by decide, show 18240/7 = 2605 from by decide, show 18240/8 = 2280 from by decide, show 18240/9 = 2026 from by decide, show 18240/10 = 1824 from by decide]
    exact comparison_18240
  · rw [show 8000+40*257 = 18280 from by decide]
    simp only [Row, show 18280+40 = 18320 from by decide, show 18280/2 = 9140 from by decide, show 18280/3 = 6093 from by decide, show 18280/4 = 4570 from by decide, show 18280/5 = 3656 from by decide, show 18280/6 = 3046 from by decide, show 18280/7 = 2611 from by decide, show 18280/8 = 2285 from by decide, show 18280/9 = 2031 from by decide, show 18280/10 = 1828 from by decide]
    exact comparison_18280
  · rw [show 8000+40*258 = 18320 from by decide]
    simp only [Row, show 18320+40 = 18360 from by decide, show 18320/2 = 9160 from by decide, show 18320/3 = 6106 from by decide, show 18320/4 = 4580 from by decide, show 18320/5 = 3664 from by decide, show 18320/6 = 3053 from by decide, show 18320/7 = 2617 from by decide, show 18320/8 = 2290 from by decide, show 18320/9 = 2035 from by decide, show 18320/10 = 1832 from by decide]
    exact comparison_18320
  · rw [show 8000+40*259 = 18360 from by decide]
    simp only [Row, show 18360+40 = 18400 from by decide, show 18360/2 = 9180 from by decide, show 18360/3 = 6120 from by decide, show 18360/4 = 4590 from by decide, show 18360/5 = 3672 from by decide, show 18360/6 = 3060 from by decide, show 18360/7 = 2622 from by decide, show 18360/8 = 2295 from by decide, show 18360/9 = 2040 from by decide, show 18360/10 = 1836 from by decide]
    exact comparison_18360
  · rw [show 8000+40*260 = 18400 from by decide]
    simp only [Row, show 18400+40 = 18440 from by decide, show 18400/2 = 9200 from by decide, show 18400/3 = 6133 from by decide, show 18400/4 = 4600 from by decide, show 18400/5 = 3680 from by decide, show 18400/6 = 3066 from by decide, show 18400/7 = 2628 from by decide, show 18400/8 = 2300 from by decide, show 18400/9 = 2044 from by decide, show 18400/10 = 1840 from by decide]
    exact comparison_18400
  · rw [show 8000+40*261 = 18440 from by decide]
    simp only [Row, show 18440+40 = 18480 from by decide, show 18440/2 = 9220 from by decide, show 18440/3 = 6146 from by decide, show 18440/4 = 4610 from by decide, show 18440/5 = 3688 from by decide, show 18440/6 = 3073 from by decide, show 18440/7 = 2634 from by decide, show 18440/8 = 2305 from by decide, show 18440/9 = 2048 from by decide, show 18440/10 = 1844 from by decide]
    exact comparison_18440
  · rw [show 8000+40*262 = 18480 from by decide]
    simp only [Row, show 18480+40 = 18520 from by decide, show 18480/2 = 9240 from by decide, show 18480/3 = 6160 from by decide, show 18480/4 = 4620 from by decide, show 18480/5 = 3696 from by decide, show 18480/6 = 3080 from by decide, show 18480/7 = 2640 from by decide, show 18480/8 = 2310 from by decide, show 18480/9 = 2053 from by decide, show 18480/10 = 1848 from by decide]
    exact comparison_18480
  · rw [show 8000+40*263 = 18520 from by decide]
    simp only [Row, show 18520+40 = 18560 from by decide, show 18520/2 = 9260 from by decide, show 18520/3 = 6173 from by decide, show 18520/4 = 4630 from by decide, show 18520/5 = 3704 from by decide, show 18520/6 = 3086 from by decide, show 18520/7 = 2645 from by decide, show 18520/8 = 2315 from by decide, show 18520/9 = 2057 from by decide, show 18520/10 = 1852 from by decide]
    exact comparison_18520
  · rw [show 8000+40*264 = 18560 from by decide]
    simp only [Row, show 18560+40 = 18600 from by decide, show 18560/2 = 9280 from by decide, show 18560/3 = 6186 from by decide, show 18560/4 = 4640 from by decide, show 18560/5 = 3712 from by decide, show 18560/6 = 3093 from by decide, show 18560/7 = 2651 from by decide, show 18560/8 = 2320 from by decide, show 18560/9 = 2062 from by decide, show 18560/10 = 1856 from by decide]
    exact comparison_18560
  · rw [show 8000+40*265 = 18600 from by decide]
    simp only [Row, show 18600+40 = 18640 from by decide, show 18600/2 = 9300 from by decide, show 18600/3 = 6200 from by decide, show 18600/4 = 4650 from by decide, show 18600/5 = 3720 from by decide, show 18600/6 = 3100 from by decide, show 18600/7 = 2657 from by decide, show 18600/8 = 2325 from by decide, show 18600/9 = 2066 from by decide, show 18600/10 = 1860 from by decide]
    exact comparison_18600
  · rw [show 8000+40*266 = 18640 from by decide]
    simp only [Row, show 18640+40 = 18680 from by decide, show 18640/2 = 9320 from by decide, show 18640/3 = 6213 from by decide, show 18640/4 = 4660 from by decide, show 18640/5 = 3728 from by decide, show 18640/6 = 3106 from by decide, show 18640/7 = 2662 from by decide, show 18640/8 = 2330 from by decide, show 18640/9 = 2071 from by decide, show 18640/10 = 1864 from by decide]
    exact comparison_18640
  · rw [show 8000+40*267 = 18680 from by decide]
    simp only [Row, show 18680+40 = 18720 from by decide, show 18680/2 = 9340 from by decide, show 18680/3 = 6226 from by decide, show 18680/4 = 4670 from by decide, show 18680/5 = 3736 from by decide, show 18680/6 = 3113 from by decide, show 18680/7 = 2668 from by decide, show 18680/8 = 2335 from by decide, show 18680/9 = 2075 from by decide, show 18680/10 = 1868 from by decide]
    exact comparison_18680
  · rw [show 8000+40*268 = 18720 from by decide]
    simp only [Row, show 18720+40 = 18760 from by decide, show 18720/2 = 9360 from by decide, show 18720/3 = 6240 from by decide, show 18720/4 = 4680 from by decide, show 18720/5 = 3744 from by decide, show 18720/6 = 3120 from by decide, show 18720/7 = 2674 from by decide, show 18720/8 = 2340 from by decide, show 18720/9 = 2080 from by decide, show 18720/10 = 1872 from by decide]
    exact comparison_18720
  · rw [show 8000+40*269 = 18760 from by decide]
    simp only [Row, show 18760+40 = 18800 from by decide, show 18760/2 = 9380 from by decide, show 18760/3 = 6253 from by decide, show 18760/4 = 4690 from by decide, show 18760/5 = 3752 from by decide, show 18760/6 = 3126 from by decide, show 18760/7 = 2680 from by decide, show 18760/8 = 2345 from by decide, show 18760/9 = 2084 from by decide, show 18760/10 = 1876 from by decide]
    exact comparison_18760
  · rw [show 8000+40*270 = 18800 from by decide]
    simp only [Row, show 18800+40 = 18840 from by decide, show 18800/2 = 9400 from by decide, show 18800/3 = 6266 from by decide, show 18800/4 = 4700 from by decide, show 18800/5 = 3760 from by decide, show 18800/6 = 3133 from by decide, show 18800/7 = 2685 from by decide, show 18800/8 = 2350 from by decide, show 18800/9 = 2088 from by decide, show 18800/10 = 1880 from by decide]
    exact comparison_18800
  · rw [show 8000+40*271 = 18840 from by decide]
    simp only [Row, show 18840+40 = 18880 from by decide, show 18840/2 = 9420 from by decide, show 18840/3 = 6280 from by decide, show 18840/4 = 4710 from by decide, show 18840/5 = 3768 from by decide, show 18840/6 = 3140 from by decide, show 18840/7 = 2691 from by decide, show 18840/8 = 2355 from by decide, show 18840/9 = 2093 from by decide, show 18840/10 = 1884 from by decide]
    exact comparison_18840
  · rw [show 8000+40*272 = 18880 from by decide]
    simp only [Row, show 18880+40 = 18920 from by decide, show 18880/2 = 9440 from by decide, show 18880/3 = 6293 from by decide, show 18880/4 = 4720 from by decide, show 18880/5 = 3776 from by decide, show 18880/6 = 3146 from by decide, show 18880/7 = 2697 from by decide, show 18880/8 = 2360 from by decide, show 18880/9 = 2097 from by decide, show 18880/10 = 1888 from by decide]
    exact comparison_18880
  · rw [show 8000+40*273 = 18920 from by decide]
    simp only [Row, show 18920+40 = 18960 from by decide, show 18920/2 = 9460 from by decide, show 18920/3 = 6306 from by decide, show 18920/4 = 4730 from by decide, show 18920/5 = 3784 from by decide, show 18920/6 = 3153 from by decide, show 18920/7 = 2702 from by decide, show 18920/8 = 2365 from by decide, show 18920/9 = 2102 from by decide, show 18920/10 = 1892 from by decide]
    exact comparison_18920
  · rw [show 8000+40*274 = 18960 from by decide]
    simp only [Row, show 18960+40 = 19000 from by decide, show 18960/2 = 9480 from by decide, show 18960/3 = 6320 from by decide, show 18960/4 = 4740 from by decide, show 18960/5 = 3792 from by decide, show 18960/6 = 3160 from by decide, show 18960/7 = 2708 from by decide, show 18960/8 = 2370 from by decide, show 18960/9 = 2106 from by decide, show 18960/10 = 1896 from by decide]
    exact comparison_18960
  · rw [show 8000+40*275 = 19000 from by decide]
    simp only [Row, show 19000+40 = 19040 from by decide, show 19000/2 = 9500 from by decide, show 19000/3 = 6333 from by decide, show 19000/4 = 4750 from by decide, show 19000/5 = 3800 from by decide, show 19000/6 = 3166 from by decide, show 19000/7 = 2714 from by decide, show 19000/8 = 2375 from by decide, show 19000/9 = 2111 from by decide, show 19000/10 = 1900 from by decide]
    exact comparison_19000
  · rw [show 8000+40*276 = 19040 from by decide]
    simp only [Row, show 19040+40 = 19080 from by decide, show 19040/2 = 9520 from by decide, show 19040/3 = 6346 from by decide, show 19040/4 = 4760 from by decide, show 19040/5 = 3808 from by decide, show 19040/6 = 3173 from by decide, show 19040/7 = 2720 from by decide, show 19040/8 = 2380 from by decide, show 19040/9 = 2115 from by decide, show 19040/10 = 1904 from by decide]
    exact comparison_19040
  · rw [show 8000+40*277 = 19080 from by decide]
    simp only [Row, show 19080+40 = 19120 from by decide, show 19080/2 = 9540 from by decide, show 19080/3 = 6360 from by decide, show 19080/4 = 4770 from by decide, show 19080/5 = 3816 from by decide, show 19080/6 = 3180 from by decide, show 19080/7 = 2725 from by decide, show 19080/8 = 2385 from by decide, show 19080/9 = 2120 from by decide, show 19080/10 = 1908 from by decide]
    exact comparison_19080
  · rw [show 8000+40*278 = 19120 from by decide]
    simp only [Row, show 19120+40 = 19160 from by decide, show 19120/2 = 9560 from by decide, show 19120/3 = 6373 from by decide, show 19120/4 = 4780 from by decide, show 19120/5 = 3824 from by decide, show 19120/6 = 3186 from by decide, show 19120/7 = 2731 from by decide, show 19120/8 = 2390 from by decide, show 19120/9 = 2124 from by decide, show 19120/10 = 1912 from by decide]
    exact comparison_19120
  · rw [show 8000+40*279 = 19160 from by decide]
    simp only [Row, show 19160+40 = 19200 from by decide, show 19160/2 = 9580 from by decide, show 19160/3 = 6386 from by decide, show 19160/4 = 4790 from by decide, show 19160/5 = 3832 from by decide, show 19160/6 = 3193 from by decide, show 19160/7 = 2737 from by decide, show 19160/8 = 2395 from by decide, show 19160/9 = 2128 from by decide, show 19160/10 = 1916 from by decide]
    exact comparison_19160
  · rw [show 8000+40*280 = 19200 from by decide]
    simp only [Row, show 19200+40 = 19240 from by decide, show 19200/2 = 9600 from by decide, show 19200/3 = 6400 from by decide, show 19200/4 = 4800 from by decide, show 19200/5 = 3840 from by decide, show 19200/6 = 3200 from by decide, show 19200/7 = 2742 from by decide, show 19200/8 = 2400 from by decide, show 19200/9 = 2133 from by decide, show 19200/10 = 1920 from by decide]
    exact comparison_19200
  · rw [show 8000+40*281 = 19240 from by decide]
    simp only [Row, show 19240+40 = 19280 from by decide, show 19240/2 = 9620 from by decide, show 19240/3 = 6413 from by decide, show 19240/4 = 4810 from by decide, show 19240/5 = 3848 from by decide, show 19240/6 = 3206 from by decide, show 19240/7 = 2748 from by decide, show 19240/8 = 2405 from by decide, show 19240/9 = 2137 from by decide, show 19240/10 = 1924 from by decide]
    exact comparison_19240
  · rw [show 8000+40*282 = 19280 from by decide]
    simp only [Row, show 19280+40 = 19320 from by decide, show 19280/2 = 9640 from by decide, show 19280/3 = 6426 from by decide, show 19280/4 = 4820 from by decide, show 19280/5 = 3856 from by decide, show 19280/6 = 3213 from by decide, show 19280/7 = 2754 from by decide, show 19280/8 = 2410 from by decide, show 19280/9 = 2142 from by decide, show 19280/10 = 1928 from by decide]
    exact comparison_19280
  · rw [show 8000+40*283 = 19320 from by decide]
    simp only [Row, show 19320+40 = 19360 from by decide, show 19320/2 = 9660 from by decide, show 19320/3 = 6440 from by decide, show 19320/4 = 4830 from by decide, show 19320/5 = 3864 from by decide, show 19320/6 = 3220 from by decide, show 19320/7 = 2760 from by decide, show 19320/8 = 2415 from by decide, show 19320/9 = 2146 from by decide, show 19320/10 = 1932 from by decide]
    exact comparison_19320
  · rw [show 8000+40*284 = 19360 from by decide]
    simp only [Row, show 19360+40 = 19400 from by decide, show 19360/2 = 9680 from by decide, show 19360/3 = 6453 from by decide, show 19360/4 = 4840 from by decide, show 19360/5 = 3872 from by decide, show 19360/6 = 3226 from by decide, show 19360/7 = 2765 from by decide, show 19360/8 = 2420 from by decide, show 19360/9 = 2151 from by decide, show 19360/10 = 1936 from by decide]
    exact comparison_19360
  · rw [show 8000+40*285 = 19400 from by decide]
    simp only [Row, show 19400+40 = 19440 from by decide, show 19400/2 = 9700 from by decide, show 19400/3 = 6466 from by decide, show 19400/4 = 4850 from by decide, show 19400/5 = 3880 from by decide, show 19400/6 = 3233 from by decide, show 19400/7 = 2771 from by decide, show 19400/8 = 2425 from by decide, show 19400/9 = 2155 from by decide, show 19400/10 = 1940 from by decide]
    exact comparison_19400
  · rw [show 8000+40*286 = 19440 from by decide]
    simp only [Row, show 19440+40 = 19480 from by decide, show 19440/2 = 9720 from by decide, show 19440/3 = 6480 from by decide, show 19440/4 = 4860 from by decide, show 19440/5 = 3888 from by decide, show 19440/6 = 3240 from by decide, show 19440/7 = 2777 from by decide, show 19440/8 = 2430 from by decide, show 19440/9 = 2160 from by decide, show 19440/10 = 1944 from by decide]
    exact comparison_19440
  · rw [show 8000+40*287 = 19480 from by decide]
    simp only [Row, show 19480+40 = 19520 from by decide, show 19480/2 = 9740 from by decide, show 19480/3 = 6493 from by decide, show 19480/4 = 4870 from by decide, show 19480/5 = 3896 from by decide, show 19480/6 = 3246 from by decide, show 19480/7 = 2782 from by decide, show 19480/8 = 2435 from by decide, show 19480/9 = 2164 from by decide, show 19480/10 = 1948 from by decide]
    exact comparison_19480
  · rw [show 8000+40*288 = 19520 from by decide]
    simp only [Row, show 19520+40 = 19560 from by decide, show 19520/2 = 9760 from by decide, show 19520/3 = 6506 from by decide, show 19520/4 = 4880 from by decide, show 19520/5 = 3904 from by decide, show 19520/6 = 3253 from by decide, show 19520/7 = 2788 from by decide, show 19520/8 = 2440 from by decide, show 19520/9 = 2168 from by decide, show 19520/10 = 1952 from by decide]
    exact comparison_19520
  · rw [show 8000+40*289 = 19560 from by decide]
    simp only [Row, show 19560+40 = 19600 from by decide, show 19560/2 = 9780 from by decide, show 19560/3 = 6520 from by decide, show 19560/4 = 4890 from by decide, show 19560/5 = 3912 from by decide, show 19560/6 = 3260 from by decide, show 19560/7 = 2794 from by decide, show 19560/8 = 2445 from by decide, show 19560/9 = 2173 from by decide, show 19560/10 = 1956 from by decide]
    exact comparison_19560
  · rw [show 8000+40*290 = 19600 from by decide]
    simp only [Row, show 19600+40 = 19640 from by decide, show 19600/2 = 9800 from by decide, show 19600/3 = 6533 from by decide, show 19600/4 = 4900 from by decide, show 19600/5 = 3920 from by decide, show 19600/6 = 3266 from by decide, show 19600/7 = 2800 from by decide, show 19600/8 = 2450 from by decide, show 19600/9 = 2177 from by decide, show 19600/10 = 1960 from by decide]
    exact comparison_19600
  · rw [show 8000+40*291 = 19640 from by decide]
    simp only [Row, show 19640+40 = 19680 from by decide, show 19640/2 = 9820 from by decide, show 19640/3 = 6546 from by decide, show 19640/4 = 4910 from by decide, show 19640/5 = 3928 from by decide, show 19640/6 = 3273 from by decide, show 19640/7 = 2805 from by decide, show 19640/8 = 2455 from by decide, show 19640/9 = 2182 from by decide, show 19640/10 = 1964 from by decide]
    exact comparison_19640
  · rw [show 8000+40*292 = 19680 from by decide]
    simp only [Row, show 19680+40 = 19720 from by decide, show 19680/2 = 9840 from by decide, show 19680/3 = 6560 from by decide, show 19680/4 = 4920 from by decide, show 19680/5 = 3936 from by decide, show 19680/6 = 3280 from by decide, show 19680/7 = 2811 from by decide, show 19680/8 = 2460 from by decide, show 19680/9 = 2186 from by decide, show 19680/10 = 1968 from by decide]
    exact comparison_19680
  · rw [show 8000+40*293 = 19720 from by decide]
    simp only [Row, show 19720+40 = 19760 from by decide, show 19720/2 = 9860 from by decide, show 19720/3 = 6573 from by decide, show 19720/4 = 4930 from by decide, show 19720/5 = 3944 from by decide, show 19720/6 = 3286 from by decide, show 19720/7 = 2817 from by decide, show 19720/8 = 2465 from by decide, show 19720/9 = 2191 from by decide, show 19720/10 = 1972 from by decide]
    exact comparison_19720
  · rw [show 8000+40*294 = 19760 from by decide]
    simp only [Row, show 19760+40 = 19800 from by decide, show 19760/2 = 9880 from by decide, show 19760/3 = 6586 from by decide, show 19760/4 = 4940 from by decide, show 19760/5 = 3952 from by decide, show 19760/6 = 3293 from by decide, show 19760/7 = 2822 from by decide, show 19760/8 = 2470 from by decide, show 19760/9 = 2195 from by decide, show 19760/10 = 1976 from by decide]
    exact comparison_19760
  · rw [show 8000+40*295 = 19800 from by decide]
    simp only [Row, show 19800+40 = 19840 from by decide, show 19800/2 = 9900 from by decide, show 19800/3 = 6600 from by decide, show 19800/4 = 4950 from by decide, show 19800/5 = 3960 from by decide, show 19800/6 = 3300 from by decide, show 19800/7 = 2828 from by decide, show 19800/8 = 2475 from by decide, show 19800/9 = 2200 from by decide, show 19800/10 = 1980 from by decide]
    exact comparison_19800
  · rw [show 8000+40*296 = 19840 from by decide]
    simp only [Row, show 19840+40 = 19880 from by decide, show 19840/2 = 9920 from by decide, show 19840/3 = 6613 from by decide, show 19840/4 = 4960 from by decide, show 19840/5 = 3968 from by decide, show 19840/6 = 3306 from by decide, show 19840/7 = 2834 from by decide, show 19840/8 = 2480 from by decide, show 19840/9 = 2204 from by decide, show 19840/10 = 1984 from by decide]
    exact comparison_19840
  · rw [show 8000+40*297 = 19880 from by decide]
    simp only [Row, show 19880+40 = 19920 from by decide, show 19880/2 = 9940 from by decide, show 19880/3 = 6626 from by decide, show 19880/4 = 4970 from by decide, show 19880/5 = 3976 from by decide, show 19880/6 = 3313 from by decide, show 19880/7 = 2840 from by decide, show 19880/8 = 2485 from by decide, show 19880/9 = 2208 from by decide, show 19880/10 = 1988 from by decide]
    exact comparison_19880
  · rw [show 8000+40*298 = 19920 from by decide]
    simp only [Row, show 19920+40 = 19960 from by decide, show 19920/2 = 9960 from by decide, show 19920/3 = 6640 from by decide, show 19920/4 = 4980 from by decide, show 19920/5 = 3984 from by decide, show 19920/6 = 3320 from by decide, show 19920/7 = 2845 from by decide, show 19920/8 = 2490 from by decide, show 19920/9 = 2213 from by decide, show 19920/10 = 1992 from by decide]
    exact comparison_19920
  · rw [show 8000+40*299 = 19960 from by decide]
    simp only [Row, show 19960+40 = 20000 from by decide, show 19960/2 = 9980 from by decide, show 19960/3 = 6653 from by decide, show 19960/4 = 4990 from by decide, show 19960/5 = 3992 from by decide, show 19960/6 = 3326 from by decide, show 19960/7 = 2851 from by decide, show 19960/8 = 2495 from by decide, show 19960/9 = 2217 from by decide, show 19960/10 = 1996 from by decide]
    exact comparison_19960

private theorem rowGroup_300 (k : ℕ) (h1 : 300 ≤ k) (h2 : k < 350) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*300 = 20000 from by decide]
    simp only [Row, show 20000+40 = 20040 from by decide, show 20000/2 = 10000 from by decide, show 20000/3 = 6666 from by decide, show 20000/4 = 5000 from by decide, show 20000/5 = 4000 from by decide, show 20000/6 = 3333 from by decide, show 20000/7 = 2857 from by decide, show 20000/8 = 2500 from by decide, show 20000/9 = 2222 from by decide, show 20000/10 = 2000 from by decide]
    exact comparison_20000
  · rw [show 8000+40*301 = 20040 from by decide]
    simp only [Row, show 20040+40 = 20080 from by decide, show 20040/2 = 10020 from by decide, show 20040/3 = 6680 from by decide, show 20040/4 = 5010 from by decide, show 20040/5 = 4008 from by decide, show 20040/6 = 3340 from by decide, show 20040/7 = 2862 from by decide, show 20040/8 = 2505 from by decide, show 20040/9 = 2226 from by decide, show 20040/10 = 2004 from by decide]
    exact comparison_20040
  · rw [show 8000+40*302 = 20080 from by decide]
    simp only [Row, show 20080+40 = 20120 from by decide, show 20080/2 = 10040 from by decide, show 20080/3 = 6693 from by decide, show 20080/4 = 5020 from by decide, show 20080/5 = 4016 from by decide, show 20080/6 = 3346 from by decide, show 20080/7 = 2868 from by decide, show 20080/8 = 2510 from by decide, show 20080/9 = 2231 from by decide, show 20080/10 = 2008 from by decide]
    exact comparison_20080
  · rw [show 8000+40*303 = 20120 from by decide]
    simp only [Row, show 20120+40 = 20160 from by decide, show 20120/2 = 10060 from by decide, show 20120/3 = 6706 from by decide, show 20120/4 = 5030 from by decide, show 20120/5 = 4024 from by decide, show 20120/6 = 3353 from by decide, show 20120/7 = 2874 from by decide, show 20120/8 = 2515 from by decide, show 20120/9 = 2235 from by decide, show 20120/10 = 2012 from by decide]
    exact comparison_20120
  · rw [show 8000+40*304 = 20160 from by decide]
    simp only [Row, show 20160+40 = 20200 from by decide, show 20160/2 = 10080 from by decide, show 20160/3 = 6720 from by decide, show 20160/4 = 5040 from by decide, show 20160/5 = 4032 from by decide, show 20160/6 = 3360 from by decide, show 20160/7 = 2880 from by decide, show 20160/8 = 2520 from by decide, show 20160/9 = 2240 from by decide, show 20160/10 = 2016 from by decide]
    exact comparison_20160
  · rw [show 8000+40*305 = 20200 from by decide]
    simp only [Row, show 20200+40 = 20240 from by decide, show 20200/2 = 10100 from by decide, show 20200/3 = 6733 from by decide, show 20200/4 = 5050 from by decide, show 20200/5 = 4040 from by decide, show 20200/6 = 3366 from by decide, show 20200/7 = 2885 from by decide, show 20200/8 = 2525 from by decide, show 20200/9 = 2244 from by decide, show 20200/10 = 2020 from by decide]
    exact comparison_20200
  · rw [show 8000+40*306 = 20240 from by decide]
    simp only [Row, show 20240+40 = 20280 from by decide, show 20240/2 = 10120 from by decide, show 20240/3 = 6746 from by decide, show 20240/4 = 5060 from by decide, show 20240/5 = 4048 from by decide, show 20240/6 = 3373 from by decide, show 20240/7 = 2891 from by decide, show 20240/8 = 2530 from by decide, show 20240/9 = 2248 from by decide, show 20240/10 = 2024 from by decide]
    exact comparison_20240
  · rw [show 8000+40*307 = 20280 from by decide]
    simp only [Row, show 20280+40 = 20320 from by decide, show 20280/2 = 10140 from by decide, show 20280/3 = 6760 from by decide, show 20280/4 = 5070 from by decide, show 20280/5 = 4056 from by decide, show 20280/6 = 3380 from by decide, show 20280/7 = 2897 from by decide, show 20280/8 = 2535 from by decide, show 20280/9 = 2253 from by decide, show 20280/10 = 2028 from by decide]
    exact comparison_20280
  · rw [show 8000+40*308 = 20320 from by decide]
    simp only [Row, show 20320+40 = 20360 from by decide, show 20320/2 = 10160 from by decide, show 20320/3 = 6773 from by decide, show 20320/4 = 5080 from by decide, show 20320/5 = 4064 from by decide, show 20320/6 = 3386 from by decide, show 20320/7 = 2902 from by decide, show 20320/8 = 2540 from by decide, show 20320/9 = 2257 from by decide, show 20320/10 = 2032 from by decide]
    exact comparison_20320
  · rw [show 8000+40*309 = 20360 from by decide]
    simp only [Row, show 20360+40 = 20400 from by decide, show 20360/2 = 10180 from by decide, show 20360/3 = 6786 from by decide, show 20360/4 = 5090 from by decide, show 20360/5 = 4072 from by decide, show 20360/6 = 3393 from by decide, show 20360/7 = 2908 from by decide, show 20360/8 = 2545 from by decide, show 20360/9 = 2262 from by decide, show 20360/10 = 2036 from by decide]
    exact comparison_20360
  · rw [show 8000+40*310 = 20400 from by decide]
    simp only [Row, show 20400+40 = 20440 from by decide, show 20400/2 = 10200 from by decide, show 20400/3 = 6800 from by decide, show 20400/4 = 5100 from by decide, show 20400/5 = 4080 from by decide, show 20400/6 = 3400 from by decide, show 20400/7 = 2914 from by decide, show 20400/8 = 2550 from by decide, show 20400/9 = 2266 from by decide, show 20400/10 = 2040 from by decide]
    exact comparison_20400
  · rw [show 8000+40*311 = 20440 from by decide]
    simp only [Row, show 20440+40 = 20480 from by decide, show 20440/2 = 10220 from by decide, show 20440/3 = 6813 from by decide, show 20440/4 = 5110 from by decide, show 20440/5 = 4088 from by decide, show 20440/6 = 3406 from by decide, show 20440/7 = 2920 from by decide, show 20440/8 = 2555 from by decide, show 20440/9 = 2271 from by decide, show 20440/10 = 2044 from by decide]
    exact comparison_20440
  · rw [show 8000+40*312 = 20480 from by decide]
    simp only [Row, show 20480+40 = 20520 from by decide, show 20480/2 = 10240 from by decide, show 20480/3 = 6826 from by decide, show 20480/4 = 5120 from by decide, show 20480/5 = 4096 from by decide, show 20480/6 = 3413 from by decide, show 20480/7 = 2925 from by decide, show 20480/8 = 2560 from by decide, show 20480/9 = 2275 from by decide, show 20480/10 = 2048 from by decide]
    exact comparison_20480
  · rw [show 8000+40*313 = 20520 from by decide]
    simp only [Row, show 20520+40 = 20560 from by decide, show 20520/2 = 10260 from by decide, show 20520/3 = 6840 from by decide, show 20520/4 = 5130 from by decide, show 20520/5 = 4104 from by decide, show 20520/6 = 3420 from by decide, show 20520/7 = 2931 from by decide, show 20520/8 = 2565 from by decide, show 20520/9 = 2280 from by decide, show 20520/10 = 2052 from by decide]
    exact comparison_20520
  · rw [show 8000+40*314 = 20560 from by decide]
    simp only [Row, show 20560+40 = 20600 from by decide, show 20560/2 = 10280 from by decide, show 20560/3 = 6853 from by decide, show 20560/4 = 5140 from by decide, show 20560/5 = 4112 from by decide, show 20560/6 = 3426 from by decide, show 20560/7 = 2937 from by decide, show 20560/8 = 2570 from by decide, show 20560/9 = 2284 from by decide, show 20560/10 = 2056 from by decide]
    exact comparison_20560
  · rw [show 8000+40*315 = 20600 from by decide]
    simp only [Row, show 20600+40 = 20640 from by decide, show 20600/2 = 10300 from by decide, show 20600/3 = 6866 from by decide, show 20600/4 = 5150 from by decide, show 20600/5 = 4120 from by decide, show 20600/6 = 3433 from by decide, show 20600/7 = 2942 from by decide, show 20600/8 = 2575 from by decide, show 20600/9 = 2288 from by decide, show 20600/10 = 2060 from by decide]
    exact comparison_20600
  · rw [show 8000+40*316 = 20640 from by decide]
    simp only [Row, show 20640+40 = 20680 from by decide, show 20640/2 = 10320 from by decide, show 20640/3 = 6880 from by decide, show 20640/4 = 5160 from by decide, show 20640/5 = 4128 from by decide, show 20640/6 = 3440 from by decide, show 20640/7 = 2948 from by decide, show 20640/8 = 2580 from by decide, show 20640/9 = 2293 from by decide, show 20640/10 = 2064 from by decide]
    exact comparison_20640
  · rw [show 8000+40*317 = 20680 from by decide]
    simp only [Row, show 20680+40 = 20720 from by decide, show 20680/2 = 10340 from by decide, show 20680/3 = 6893 from by decide, show 20680/4 = 5170 from by decide, show 20680/5 = 4136 from by decide, show 20680/6 = 3446 from by decide, show 20680/7 = 2954 from by decide, show 20680/8 = 2585 from by decide, show 20680/9 = 2297 from by decide, show 20680/10 = 2068 from by decide]
    exact comparison_20680
  · rw [show 8000+40*318 = 20720 from by decide]
    simp only [Row, show 20720+40 = 20760 from by decide, show 20720/2 = 10360 from by decide, show 20720/3 = 6906 from by decide, show 20720/4 = 5180 from by decide, show 20720/5 = 4144 from by decide, show 20720/6 = 3453 from by decide, show 20720/7 = 2960 from by decide, show 20720/8 = 2590 from by decide, show 20720/9 = 2302 from by decide, show 20720/10 = 2072 from by decide]
    exact comparison_20720
  · rw [show 8000+40*319 = 20760 from by decide]
    simp only [Row, show 20760+40 = 20800 from by decide, show 20760/2 = 10380 from by decide, show 20760/3 = 6920 from by decide, show 20760/4 = 5190 from by decide, show 20760/5 = 4152 from by decide, show 20760/6 = 3460 from by decide, show 20760/7 = 2965 from by decide, show 20760/8 = 2595 from by decide, show 20760/9 = 2306 from by decide, show 20760/10 = 2076 from by decide]
    exact comparison_20760
  · rw [show 8000+40*320 = 20800 from by decide]
    simp only [Row, show 20800+40 = 20840 from by decide, show 20800/2 = 10400 from by decide, show 20800/3 = 6933 from by decide, show 20800/4 = 5200 from by decide, show 20800/5 = 4160 from by decide, show 20800/6 = 3466 from by decide, show 20800/7 = 2971 from by decide, show 20800/8 = 2600 from by decide, show 20800/9 = 2311 from by decide, show 20800/10 = 2080 from by decide]
    exact comparison_20800
  · rw [show 8000+40*321 = 20840 from by decide]
    simp only [Row, show 20840+40 = 20880 from by decide, show 20840/2 = 10420 from by decide, show 20840/3 = 6946 from by decide, show 20840/4 = 5210 from by decide, show 20840/5 = 4168 from by decide, show 20840/6 = 3473 from by decide, show 20840/7 = 2977 from by decide, show 20840/8 = 2605 from by decide, show 20840/9 = 2315 from by decide, show 20840/10 = 2084 from by decide]
    exact comparison_20840
  · rw [show 8000+40*322 = 20880 from by decide]
    simp only [Row, show 20880+40 = 20920 from by decide, show 20880/2 = 10440 from by decide, show 20880/3 = 6960 from by decide, show 20880/4 = 5220 from by decide, show 20880/5 = 4176 from by decide, show 20880/6 = 3480 from by decide, show 20880/7 = 2982 from by decide, show 20880/8 = 2610 from by decide, show 20880/9 = 2320 from by decide, show 20880/10 = 2088 from by decide]
    exact comparison_20880
  · rw [show 8000+40*323 = 20920 from by decide]
    simp only [Row, show 20920+40 = 20960 from by decide, show 20920/2 = 10460 from by decide, show 20920/3 = 6973 from by decide, show 20920/4 = 5230 from by decide, show 20920/5 = 4184 from by decide, show 20920/6 = 3486 from by decide, show 20920/7 = 2988 from by decide, show 20920/8 = 2615 from by decide, show 20920/9 = 2324 from by decide, show 20920/10 = 2092 from by decide]
    exact comparison_20920
  · rw [show 8000+40*324 = 20960 from by decide]
    simp only [Row, show 20960+40 = 21000 from by decide, show 20960/2 = 10480 from by decide, show 20960/3 = 6986 from by decide, show 20960/4 = 5240 from by decide, show 20960/5 = 4192 from by decide, show 20960/6 = 3493 from by decide, show 20960/7 = 2994 from by decide, show 20960/8 = 2620 from by decide, show 20960/9 = 2328 from by decide, show 20960/10 = 2096 from by decide]
    exact comparison_20960
  · rw [show 8000+40*325 = 21000 from by decide]
    simp only [Row, show 21000+40 = 21040 from by decide, show 21000/2 = 10500 from by decide, show 21000/3 = 7000 from by decide, show 21000/4 = 5250 from by decide, show 21000/5 = 4200 from by decide, show 21000/6 = 3500 from by decide, show 21000/7 = 3000 from by decide, show 21000/8 = 2625 from by decide, show 21000/9 = 2333 from by decide, show 21000/10 = 2100 from by decide]
    exact comparison_21000
  · rw [show 8000+40*326 = 21040 from by decide]
    simp only [Row, show 21040+40 = 21080 from by decide, show 21040/2 = 10520 from by decide, show 21040/3 = 7013 from by decide, show 21040/4 = 5260 from by decide, show 21040/5 = 4208 from by decide, show 21040/6 = 3506 from by decide, show 21040/7 = 3005 from by decide, show 21040/8 = 2630 from by decide, show 21040/9 = 2337 from by decide, show 21040/10 = 2104 from by decide]
    exact comparison_21040
  · rw [show 8000+40*327 = 21080 from by decide]
    simp only [Row, show 21080+40 = 21120 from by decide, show 21080/2 = 10540 from by decide, show 21080/3 = 7026 from by decide, show 21080/4 = 5270 from by decide, show 21080/5 = 4216 from by decide, show 21080/6 = 3513 from by decide, show 21080/7 = 3011 from by decide, show 21080/8 = 2635 from by decide, show 21080/9 = 2342 from by decide, show 21080/10 = 2108 from by decide]
    exact comparison_21080
  · rw [show 8000+40*328 = 21120 from by decide]
    simp only [Row, show 21120+40 = 21160 from by decide, show 21120/2 = 10560 from by decide, show 21120/3 = 7040 from by decide, show 21120/4 = 5280 from by decide, show 21120/5 = 4224 from by decide, show 21120/6 = 3520 from by decide, show 21120/7 = 3017 from by decide, show 21120/8 = 2640 from by decide, show 21120/9 = 2346 from by decide, show 21120/10 = 2112 from by decide]
    exact comparison_21120
  · rw [show 8000+40*329 = 21160 from by decide]
    simp only [Row, show 21160+40 = 21200 from by decide, show 21160/2 = 10580 from by decide, show 21160/3 = 7053 from by decide, show 21160/4 = 5290 from by decide, show 21160/5 = 4232 from by decide, show 21160/6 = 3526 from by decide, show 21160/7 = 3022 from by decide, show 21160/8 = 2645 from by decide, show 21160/9 = 2351 from by decide, show 21160/10 = 2116 from by decide]
    exact comparison_21160
  · rw [show 8000+40*330 = 21200 from by decide]
    simp only [Row, show 21200+40 = 21240 from by decide, show 21200/2 = 10600 from by decide, show 21200/3 = 7066 from by decide, show 21200/4 = 5300 from by decide, show 21200/5 = 4240 from by decide, show 21200/6 = 3533 from by decide, show 21200/7 = 3028 from by decide, show 21200/8 = 2650 from by decide, show 21200/9 = 2355 from by decide, show 21200/10 = 2120 from by decide]
    exact comparison_21200
  · rw [show 8000+40*331 = 21240 from by decide]
    simp only [Row, show 21240+40 = 21280 from by decide, show 21240/2 = 10620 from by decide, show 21240/3 = 7080 from by decide, show 21240/4 = 5310 from by decide, show 21240/5 = 4248 from by decide, show 21240/6 = 3540 from by decide, show 21240/7 = 3034 from by decide, show 21240/8 = 2655 from by decide, show 21240/9 = 2360 from by decide, show 21240/10 = 2124 from by decide]
    exact comparison_21240
  · rw [show 8000+40*332 = 21280 from by decide]
    simp only [Row, show 21280+40 = 21320 from by decide, show 21280/2 = 10640 from by decide, show 21280/3 = 7093 from by decide, show 21280/4 = 5320 from by decide, show 21280/5 = 4256 from by decide, show 21280/6 = 3546 from by decide, show 21280/7 = 3040 from by decide, show 21280/8 = 2660 from by decide, show 21280/9 = 2364 from by decide, show 21280/10 = 2128 from by decide]
    exact comparison_21280
  · rw [show 8000+40*333 = 21320 from by decide]
    simp only [Row, show 21320+40 = 21360 from by decide, show 21320/2 = 10660 from by decide, show 21320/3 = 7106 from by decide, show 21320/4 = 5330 from by decide, show 21320/5 = 4264 from by decide, show 21320/6 = 3553 from by decide, show 21320/7 = 3045 from by decide, show 21320/8 = 2665 from by decide, show 21320/9 = 2368 from by decide, show 21320/10 = 2132 from by decide]
    exact comparison_21320
  · rw [show 8000+40*334 = 21360 from by decide]
    simp only [Row, show 21360+40 = 21400 from by decide, show 21360/2 = 10680 from by decide, show 21360/3 = 7120 from by decide, show 21360/4 = 5340 from by decide, show 21360/5 = 4272 from by decide, show 21360/6 = 3560 from by decide, show 21360/7 = 3051 from by decide, show 21360/8 = 2670 from by decide, show 21360/9 = 2373 from by decide, show 21360/10 = 2136 from by decide]
    exact comparison_21360
  · rw [show 8000+40*335 = 21400 from by decide]
    simp only [Row, show 21400+40 = 21440 from by decide, show 21400/2 = 10700 from by decide, show 21400/3 = 7133 from by decide, show 21400/4 = 5350 from by decide, show 21400/5 = 4280 from by decide, show 21400/6 = 3566 from by decide, show 21400/7 = 3057 from by decide, show 21400/8 = 2675 from by decide, show 21400/9 = 2377 from by decide, show 21400/10 = 2140 from by decide]
    exact comparison_21400
  · rw [show 8000+40*336 = 21440 from by decide]
    simp only [Row, show 21440+40 = 21480 from by decide, show 21440/2 = 10720 from by decide, show 21440/3 = 7146 from by decide, show 21440/4 = 5360 from by decide, show 21440/5 = 4288 from by decide, show 21440/6 = 3573 from by decide, show 21440/7 = 3062 from by decide, show 21440/8 = 2680 from by decide, show 21440/9 = 2382 from by decide, show 21440/10 = 2144 from by decide]
    exact comparison_21440
  · rw [show 8000+40*337 = 21480 from by decide]
    simp only [Row, show 21480+40 = 21520 from by decide, show 21480/2 = 10740 from by decide, show 21480/3 = 7160 from by decide, show 21480/4 = 5370 from by decide, show 21480/5 = 4296 from by decide, show 21480/6 = 3580 from by decide, show 21480/7 = 3068 from by decide, show 21480/8 = 2685 from by decide, show 21480/9 = 2386 from by decide, show 21480/10 = 2148 from by decide]
    exact comparison_21480
  · rw [show 8000+40*338 = 21520 from by decide]
    simp only [Row, show 21520+40 = 21560 from by decide, show 21520/2 = 10760 from by decide, show 21520/3 = 7173 from by decide, show 21520/4 = 5380 from by decide, show 21520/5 = 4304 from by decide, show 21520/6 = 3586 from by decide, show 21520/7 = 3074 from by decide, show 21520/8 = 2690 from by decide, show 21520/9 = 2391 from by decide, show 21520/10 = 2152 from by decide]
    exact comparison_21520
  · rw [show 8000+40*339 = 21560 from by decide]
    simp only [Row, show 21560+40 = 21600 from by decide, show 21560/2 = 10780 from by decide, show 21560/3 = 7186 from by decide, show 21560/4 = 5390 from by decide, show 21560/5 = 4312 from by decide, show 21560/6 = 3593 from by decide, show 21560/7 = 3080 from by decide, show 21560/8 = 2695 from by decide, show 21560/9 = 2395 from by decide, show 21560/10 = 2156 from by decide]
    exact comparison_21560
  · rw [show 8000+40*340 = 21600 from by decide]
    simp only [Row, show 21600+40 = 21640 from by decide, show 21600/2 = 10800 from by decide, show 21600/3 = 7200 from by decide, show 21600/4 = 5400 from by decide, show 21600/5 = 4320 from by decide, show 21600/6 = 3600 from by decide, show 21600/7 = 3085 from by decide, show 21600/8 = 2700 from by decide, show 21600/9 = 2400 from by decide, show 21600/10 = 2160 from by decide]
    exact comparison_21600
  · rw [show 8000+40*341 = 21640 from by decide]
    simp only [Row, show 21640+40 = 21680 from by decide, show 21640/2 = 10820 from by decide, show 21640/3 = 7213 from by decide, show 21640/4 = 5410 from by decide, show 21640/5 = 4328 from by decide, show 21640/6 = 3606 from by decide, show 21640/7 = 3091 from by decide, show 21640/8 = 2705 from by decide, show 21640/9 = 2404 from by decide, show 21640/10 = 2164 from by decide]
    exact comparison_21640
  · rw [show 8000+40*342 = 21680 from by decide]
    simp only [Row, show 21680+40 = 21720 from by decide, show 21680/2 = 10840 from by decide, show 21680/3 = 7226 from by decide, show 21680/4 = 5420 from by decide, show 21680/5 = 4336 from by decide, show 21680/6 = 3613 from by decide, show 21680/7 = 3097 from by decide, show 21680/8 = 2710 from by decide, show 21680/9 = 2408 from by decide, show 21680/10 = 2168 from by decide]
    exact comparison_21680
  · rw [show 8000+40*343 = 21720 from by decide]
    simp only [Row, show 21720+40 = 21760 from by decide, show 21720/2 = 10860 from by decide, show 21720/3 = 7240 from by decide, show 21720/4 = 5430 from by decide, show 21720/5 = 4344 from by decide, show 21720/6 = 3620 from by decide, show 21720/7 = 3102 from by decide, show 21720/8 = 2715 from by decide, show 21720/9 = 2413 from by decide, show 21720/10 = 2172 from by decide]
    exact comparison_21720
  · rw [show 8000+40*344 = 21760 from by decide]
    simp only [Row, show 21760+40 = 21800 from by decide, show 21760/2 = 10880 from by decide, show 21760/3 = 7253 from by decide, show 21760/4 = 5440 from by decide, show 21760/5 = 4352 from by decide, show 21760/6 = 3626 from by decide, show 21760/7 = 3108 from by decide, show 21760/8 = 2720 from by decide, show 21760/9 = 2417 from by decide, show 21760/10 = 2176 from by decide]
    exact comparison_21760
  · rw [show 8000+40*345 = 21800 from by decide]
    simp only [Row, show 21800+40 = 21840 from by decide, show 21800/2 = 10900 from by decide, show 21800/3 = 7266 from by decide, show 21800/4 = 5450 from by decide, show 21800/5 = 4360 from by decide, show 21800/6 = 3633 from by decide, show 21800/7 = 3114 from by decide, show 21800/8 = 2725 from by decide, show 21800/9 = 2422 from by decide, show 21800/10 = 2180 from by decide]
    exact comparison_21800
  · rw [show 8000+40*346 = 21840 from by decide]
    simp only [Row, show 21840+40 = 21880 from by decide, show 21840/2 = 10920 from by decide, show 21840/3 = 7280 from by decide, show 21840/4 = 5460 from by decide, show 21840/5 = 4368 from by decide, show 21840/6 = 3640 from by decide, show 21840/7 = 3120 from by decide, show 21840/8 = 2730 from by decide, show 21840/9 = 2426 from by decide, show 21840/10 = 2184 from by decide]
    exact comparison_21840
  · rw [show 8000+40*347 = 21880 from by decide]
    simp only [Row, show 21880+40 = 21920 from by decide, show 21880/2 = 10940 from by decide, show 21880/3 = 7293 from by decide, show 21880/4 = 5470 from by decide, show 21880/5 = 4376 from by decide, show 21880/6 = 3646 from by decide, show 21880/7 = 3125 from by decide, show 21880/8 = 2735 from by decide, show 21880/9 = 2431 from by decide, show 21880/10 = 2188 from by decide]
    exact comparison_21880
  · rw [show 8000+40*348 = 21920 from by decide]
    simp only [Row, show 21920+40 = 21960 from by decide, show 21920/2 = 10960 from by decide, show 21920/3 = 7306 from by decide, show 21920/4 = 5480 from by decide, show 21920/5 = 4384 from by decide, show 21920/6 = 3653 from by decide, show 21920/7 = 3131 from by decide, show 21920/8 = 2740 from by decide, show 21920/9 = 2435 from by decide, show 21920/10 = 2192 from by decide]
    exact comparison_21920
  · rw [show 8000+40*349 = 21960 from by decide]
    simp only [Row, show 21960+40 = 22000 from by decide, show 21960/2 = 10980 from by decide, show 21960/3 = 7320 from by decide, show 21960/4 = 5490 from by decide, show 21960/5 = 4392 from by decide, show 21960/6 = 3660 from by decide, show 21960/7 = 3137 from by decide, show 21960/8 = 2745 from by decide, show 21960/9 = 2440 from by decide, show 21960/10 = 2196 from by decide]
    exact comparison_21960

private theorem rowGroup_350 (k : ℕ) (h1 : 350 ≤ k) (h2 : k < 400) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*350 = 22000 from by decide]
    simp only [Row, show 22000+40 = 22040 from by decide, show 22000/2 = 11000 from by decide, show 22000/3 = 7333 from by decide, show 22000/4 = 5500 from by decide, show 22000/5 = 4400 from by decide, show 22000/6 = 3666 from by decide, show 22000/7 = 3142 from by decide, show 22000/8 = 2750 from by decide, show 22000/9 = 2444 from by decide, show 22000/10 = 2200 from by decide]
    exact comparison_22000
  · rw [show 8000+40*351 = 22040 from by decide]
    simp only [Row, show 22040+40 = 22080 from by decide, show 22040/2 = 11020 from by decide, show 22040/3 = 7346 from by decide, show 22040/4 = 5510 from by decide, show 22040/5 = 4408 from by decide, show 22040/6 = 3673 from by decide, show 22040/7 = 3148 from by decide, show 22040/8 = 2755 from by decide, show 22040/9 = 2448 from by decide, show 22040/10 = 2204 from by decide]
    exact comparison_22040
  · rw [show 8000+40*352 = 22080 from by decide]
    simp only [Row, show 22080+40 = 22120 from by decide, show 22080/2 = 11040 from by decide, show 22080/3 = 7360 from by decide, show 22080/4 = 5520 from by decide, show 22080/5 = 4416 from by decide, show 22080/6 = 3680 from by decide, show 22080/7 = 3154 from by decide, show 22080/8 = 2760 from by decide, show 22080/9 = 2453 from by decide, show 22080/10 = 2208 from by decide]
    exact comparison_22080
  · rw [show 8000+40*353 = 22120 from by decide]
    simp only [Row, show 22120+40 = 22160 from by decide, show 22120/2 = 11060 from by decide, show 22120/3 = 7373 from by decide, show 22120/4 = 5530 from by decide, show 22120/5 = 4424 from by decide, show 22120/6 = 3686 from by decide, show 22120/7 = 3160 from by decide, show 22120/8 = 2765 from by decide, show 22120/9 = 2457 from by decide, show 22120/10 = 2212 from by decide]
    exact comparison_22120
  · rw [show 8000+40*354 = 22160 from by decide]
    simp only [Row, show 22160+40 = 22200 from by decide, show 22160/2 = 11080 from by decide, show 22160/3 = 7386 from by decide, show 22160/4 = 5540 from by decide, show 22160/5 = 4432 from by decide, show 22160/6 = 3693 from by decide, show 22160/7 = 3165 from by decide, show 22160/8 = 2770 from by decide, show 22160/9 = 2462 from by decide, show 22160/10 = 2216 from by decide]
    exact comparison_22160
  · rw [show 8000+40*355 = 22200 from by decide]
    simp only [Row, show 22200+40 = 22240 from by decide, show 22200/2 = 11100 from by decide, show 22200/3 = 7400 from by decide, show 22200/4 = 5550 from by decide, show 22200/5 = 4440 from by decide, show 22200/6 = 3700 from by decide, show 22200/7 = 3171 from by decide, show 22200/8 = 2775 from by decide, show 22200/9 = 2466 from by decide, show 22200/10 = 2220 from by decide]
    exact comparison_22200
  · rw [show 8000+40*356 = 22240 from by decide]
    simp only [Row, show 22240+40 = 22280 from by decide, show 22240/2 = 11120 from by decide, show 22240/3 = 7413 from by decide, show 22240/4 = 5560 from by decide, show 22240/5 = 4448 from by decide, show 22240/6 = 3706 from by decide, show 22240/7 = 3177 from by decide, show 22240/8 = 2780 from by decide, show 22240/9 = 2471 from by decide, show 22240/10 = 2224 from by decide]
    exact comparison_22240
  · rw [show 8000+40*357 = 22280 from by decide]
    simp only [Row, show 22280+40 = 22320 from by decide, show 22280/2 = 11140 from by decide, show 22280/3 = 7426 from by decide, show 22280/4 = 5570 from by decide, show 22280/5 = 4456 from by decide, show 22280/6 = 3713 from by decide, show 22280/7 = 3182 from by decide, show 22280/8 = 2785 from by decide, show 22280/9 = 2475 from by decide, show 22280/10 = 2228 from by decide]
    exact comparison_22280
  · rw [show 8000+40*358 = 22320 from by decide]
    simp only [Row, show 22320+40 = 22360 from by decide, show 22320/2 = 11160 from by decide, show 22320/3 = 7440 from by decide, show 22320/4 = 5580 from by decide, show 22320/5 = 4464 from by decide, show 22320/6 = 3720 from by decide, show 22320/7 = 3188 from by decide, show 22320/8 = 2790 from by decide, show 22320/9 = 2480 from by decide, show 22320/10 = 2232 from by decide]
    exact comparison_22320
  · rw [show 8000+40*359 = 22360 from by decide]
    simp only [Row, show 22360+40 = 22400 from by decide, show 22360/2 = 11180 from by decide, show 22360/3 = 7453 from by decide, show 22360/4 = 5590 from by decide, show 22360/5 = 4472 from by decide, show 22360/6 = 3726 from by decide, show 22360/7 = 3194 from by decide, show 22360/8 = 2795 from by decide, show 22360/9 = 2484 from by decide, show 22360/10 = 2236 from by decide]
    exact comparison_22360
  · rw [show 8000+40*360 = 22400 from by decide]
    simp only [Row, show 22400+40 = 22440 from by decide, show 22400/2 = 11200 from by decide, show 22400/3 = 7466 from by decide, show 22400/4 = 5600 from by decide, show 22400/5 = 4480 from by decide, show 22400/6 = 3733 from by decide, show 22400/7 = 3200 from by decide, show 22400/8 = 2800 from by decide, show 22400/9 = 2488 from by decide, show 22400/10 = 2240 from by decide]
    exact comparison_22400
  · rw [show 8000+40*361 = 22440 from by decide]
    simp only [Row, show 22440+40 = 22480 from by decide, show 22440/2 = 11220 from by decide, show 22440/3 = 7480 from by decide, show 22440/4 = 5610 from by decide, show 22440/5 = 4488 from by decide, show 22440/6 = 3740 from by decide, show 22440/7 = 3205 from by decide, show 22440/8 = 2805 from by decide, show 22440/9 = 2493 from by decide, show 22440/10 = 2244 from by decide]
    exact comparison_22440
  · rw [show 8000+40*362 = 22480 from by decide]
    simp only [Row, show 22480+40 = 22520 from by decide, show 22480/2 = 11240 from by decide, show 22480/3 = 7493 from by decide, show 22480/4 = 5620 from by decide, show 22480/5 = 4496 from by decide, show 22480/6 = 3746 from by decide, show 22480/7 = 3211 from by decide, show 22480/8 = 2810 from by decide, show 22480/9 = 2497 from by decide, show 22480/10 = 2248 from by decide]
    exact comparison_22480
  · rw [show 8000+40*363 = 22520 from by decide]
    simp only [Row, show 22520+40 = 22560 from by decide, show 22520/2 = 11260 from by decide, show 22520/3 = 7506 from by decide, show 22520/4 = 5630 from by decide, show 22520/5 = 4504 from by decide, show 22520/6 = 3753 from by decide, show 22520/7 = 3217 from by decide, show 22520/8 = 2815 from by decide, show 22520/9 = 2502 from by decide, show 22520/10 = 2252 from by decide]
    exact comparison_22520
  · rw [show 8000+40*364 = 22560 from by decide]
    simp only [Row, show 22560+40 = 22600 from by decide, show 22560/2 = 11280 from by decide, show 22560/3 = 7520 from by decide, show 22560/4 = 5640 from by decide, show 22560/5 = 4512 from by decide, show 22560/6 = 3760 from by decide, show 22560/7 = 3222 from by decide, show 22560/8 = 2820 from by decide, show 22560/9 = 2506 from by decide, show 22560/10 = 2256 from by decide]
    exact comparison_22560
  · rw [show 8000+40*365 = 22600 from by decide]
    simp only [Row, show 22600+40 = 22640 from by decide, show 22600/2 = 11300 from by decide, show 22600/3 = 7533 from by decide, show 22600/4 = 5650 from by decide, show 22600/5 = 4520 from by decide, show 22600/6 = 3766 from by decide, show 22600/7 = 3228 from by decide, show 22600/8 = 2825 from by decide, show 22600/9 = 2511 from by decide, show 22600/10 = 2260 from by decide]
    exact comparison_22600
  · rw [show 8000+40*366 = 22640 from by decide]
    simp only [Row, show 22640+40 = 22680 from by decide, show 22640/2 = 11320 from by decide, show 22640/3 = 7546 from by decide, show 22640/4 = 5660 from by decide, show 22640/5 = 4528 from by decide, show 22640/6 = 3773 from by decide, show 22640/7 = 3234 from by decide, show 22640/8 = 2830 from by decide, show 22640/9 = 2515 from by decide, show 22640/10 = 2264 from by decide]
    exact comparison_22640
  · rw [show 8000+40*367 = 22680 from by decide]
    simp only [Row, show 22680+40 = 22720 from by decide, show 22680/2 = 11340 from by decide, show 22680/3 = 7560 from by decide, show 22680/4 = 5670 from by decide, show 22680/5 = 4536 from by decide, show 22680/6 = 3780 from by decide, show 22680/7 = 3240 from by decide, show 22680/8 = 2835 from by decide, show 22680/9 = 2520 from by decide, show 22680/10 = 2268 from by decide]
    exact comparison_22680
  · rw [show 8000+40*368 = 22720 from by decide]
    simp only [Row, show 22720+40 = 22760 from by decide, show 22720/2 = 11360 from by decide, show 22720/3 = 7573 from by decide, show 22720/4 = 5680 from by decide, show 22720/5 = 4544 from by decide, show 22720/6 = 3786 from by decide, show 22720/7 = 3245 from by decide, show 22720/8 = 2840 from by decide, show 22720/9 = 2524 from by decide, show 22720/10 = 2272 from by decide]
    exact comparison_22720
  · rw [show 8000+40*369 = 22760 from by decide]
    simp only [Row, show 22760+40 = 22800 from by decide, show 22760/2 = 11380 from by decide, show 22760/3 = 7586 from by decide, show 22760/4 = 5690 from by decide, show 22760/5 = 4552 from by decide, show 22760/6 = 3793 from by decide, show 22760/7 = 3251 from by decide, show 22760/8 = 2845 from by decide, show 22760/9 = 2528 from by decide, show 22760/10 = 2276 from by decide]
    exact comparison_22760
  · rw [show 8000+40*370 = 22800 from by decide]
    simp only [Row, show 22800+40 = 22840 from by decide, show 22800/2 = 11400 from by decide, show 22800/3 = 7600 from by decide, show 22800/4 = 5700 from by decide, show 22800/5 = 4560 from by decide, show 22800/6 = 3800 from by decide, show 22800/7 = 3257 from by decide, show 22800/8 = 2850 from by decide, show 22800/9 = 2533 from by decide, show 22800/10 = 2280 from by decide]
    exact comparison_22800
  · rw [show 8000+40*371 = 22840 from by decide]
    simp only [Row, show 22840+40 = 22880 from by decide, show 22840/2 = 11420 from by decide, show 22840/3 = 7613 from by decide, show 22840/4 = 5710 from by decide, show 22840/5 = 4568 from by decide, show 22840/6 = 3806 from by decide, show 22840/7 = 3262 from by decide, show 22840/8 = 2855 from by decide, show 22840/9 = 2537 from by decide, show 22840/10 = 2284 from by decide]
    exact comparison_22840
  · rw [show 8000+40*372 = 22880 from by decide]
    simp only [Row, show 22880+40 = 22920 from by decide, show 22880/2 = 11440 from by decide, show 22880/3 = 7626 from by decide, show 22880/4 = 5720 from by decide, show 22880/5 = 4576 from by decide, show 22880/6 = 3813 from by decide, show 22880/7 = 3268 from by decide, show 22880/8 = 2860 from by decide, show 22880/9 = 2542 from by decide, show 22880/10 = 2288 from by decide]
    exact comparison_22880
  · rw [show 8000+40*373 = 22920 from by decide]
    simp only [Row, show 22920+40 = 22960 from by decide, show 22920/2 = 11460 from by decide, show 22920/3 = 7640 from by decide, show 22920/4 = 5730 from by decide, show 22920/5 = 4584 from by decide, show 22920/6 = 3820 from by decide, show 22920/7 = 3274 from by decide, show 22920/8 = 2865 from by decide, show 22920/9 = 2546 from by decide, show 22920/10 = 2292 from by decide]
    exact comparison_22920
  · rw [show 8000+40*374 = 22960 from by decide]
    simp only [Row, show 22960+40 = 23000 from by decide, show 22960/2 = 11480 from by decide, show 22960/3 = 7653 from by decide, show 22960/4 = 5740 from by decide, show 22960/5 = 4592 from by decide, show 22960/6 = 3826 from by decide, show 22960/7 = 3280 from by decide, show 22960/8 = 2870 from by decide, show 22960/9 = 2551 from by decide, show 22960/10 = 2296 from by decide]
    exact comparison_22960
  · rw [show 8000+40*375 = 23000 from by decide]
    simp only [Row, show 23000+40 = 23040 from by decide, show 23000/2 = 11500 from by decide, show 23000/3 = 7666 from by decide, show 23000/4 = 5750 from by decide, show 23000/5 = 4600 from by decide, show 23000/6 = 3833 from by decide, show 23000/7 = 3285 from by decide, show 23000/8 = 2875 from by decide, show 23000/9 = 2555 from by decide, show 23000/10 = 2300 from by decide]
    exact comparison_23000
  · rw [show 8000+40*376 = 23040 from by decide]
    simp only [Row, show 23040+40 = 23080 from by decide, show 23040/2 = 11520 from by decide, show 23040/3 = 7680 from by decide, show 23040/4 = 5760 from by decide, show 23040/5 = 4608 from by decide, show 23040/6 = 3840 from by decide, show 23040/7 = 3291 from by decide, show 23040/8 = 2880 from by decide, show 23040/9 = 2560 from by decide, show 23040/10 = 2304 from by decide]
    exact comparison_23040
  · rw [show 8000+40*377 = 23080 from by decide]
    simp only [Row, show 23080+40 = 23120 from by decide, show 23080/2 = 11540 from by decide, show 23080/3 = 7693 from by decide, show 23080/4 = 5770 from by decide, show 23080/5 = 4616 from by decide, show 23080/6 = 3846 from by decide, show 23080/7 = 3297 from by decide, show 23080/8 = 2885 from by decide, show 23080/9 = 2564 from by decide, show 23080/10 = 2308 from by decide]
    exact comparison_23080
  · rw [show 8000+40*378 = 23120 from by decide]
    simp only [Row, show 23120+40 = 23160 from by decide, show 23120/2 = 11560 from by decide, show 23120/3 = 7706 from by decide, show 23120/4 = 5780 from by decide, show 23120/5 = 4624 from by decide, show 23120/6 = 3853 from by decide, show 23120/7 = 3302 from by decide, show 23120/8 = 2890 from by decide, show 23120/9 = 2568 from by decide, show 23120/10 = 2312 from by decide]
    exact comparison_23120
  · rw [show 8000+40*379 = 23160 from by decide]
    simp only [Row, show 23160+40 = 23200 from by decide, show 23160/2 = 11580 from by decide, show 23160/3 = 7720 from by decide, show 23160/4 = 5790 from by decide, show 23160/5 = 4632 from by decide, show 23160/6 = 3860 from by decide, show 23160/7 = 3308 from by decide, show 23160/8 = 2895 from by decide, show 23160/9 = 2573 from by decide, show 23160/10 = 2316 from by decide]
    exact comparison_23160
  · rw [show 8000+40*380 = 23200 from by decide]
    simp only [Row, show 23200+40 = 23240 from by decide, show 23200/2 = 11600 from by decide, show 23200/3 = 7733 from by decide, show 23200/4 = 5800 from by decide, show 23200/5 = 4640 from by decide, show 23200/6 = 3866 from by decide, show 23200/7 = 3314 from by decide, show 23200/8 = 2900 from by decide, show 23200/9 = 2577 from by decide, show 23200/10 = 2320 from by decide]
    exact comparison_23200
  · rw [show 8000+40*381 = 23240 from by decide]
    simp only [Row, show 23240+40 = 23280 from by decide, show 23240/2 = 11620 from by decide, show 23240/3 = 7746 from by decide, show 23240/4 = 5810 from by decide, show 23240/5 = 4648 from by decide, show 23240/6 = 3873 from by decide, show 23240/7 = 3320 from by decide, show 23240/8 = 2905 from by decide, show 23240/9 = 2582 from by decide, show 23240/10 = 2324 from by decide]
    exact comparison_23240
  · rw [show 8000+40*382 = 23280 from by decide]
    simp only [Row, show 23280+40 = 23320 from by decide, show 23280/2 = 11640 from by decide, show 23280/3 = 7760 from by decide, show 23280/4 = 5820 from by decide, show 23280/5 = 4656 from by decide, show 23280/6 = 3880 from by decide, show 23280/7 = 3325 from by decide, show 23280/8 = 2910 from by decide, show 23280/9 = 2586 from by decide, show 23280/10 = 2328 from by decide]
    exact comparison_23280
  · rw [show 8000+40*383 = 23320 from by decide]
    simp only [Row, show 23320+40 = 23360 from by decide, show 23320/2 = 11660 from by decide, show 23320/3 = 7773 from by decide, show 23320/4 = 5830 from by decide, show 23320/5 = 4664 from by decide, show 23320/6 = 3886 from by decide, show 23320/7 = 3331 from by decide, show 23320/8 = 2915 from by decide, show 23320/9 = 2591 from by decide, show 23320/10 = 2332 from by decide]
    exact comparison_23320
  · rw [show 8000+40*384 = 23360 from by decide]
    simp only [Row, show 23360+40 = 23400 from by decide, show 23360/2 = 11680 from by decide, show 23360/3 = 7786 from by decide, show 23360/4 = 5840 from by decide, show 23360/5 = 4672 from by decide, show 23360/6 = 3893 from by decide, show 23360/7 = 3337 from by decide, show 23360/8 = 2920 from by decide, show 23360/9 = 2595 from by decide, show 23360/10 = 2336 from by decide]
    exact comparison_23360
  · rw [show 8000+40*385 = 23400 from by decide]
    simp only [Row, show 23400+40 = 23440 from by decide, show 23400/2 = 11700 from by decide, show 23400/3 = 7800 from by decide, show 23400/4 = 5850 from by decide, show 23400/5 = 4680 from by decide, show 23400/6 = 3900 from by decide, show 23400/7 = 3342 from by decide, show 23400/8 = 2925 from by decide, show 23400/9 = 2600 from by decide, show 23400/10 = 2340 from by decide]
    exact comparison_23400
  · rw [show 8000+40*386 = 23440 from by decide]
    simp only [Row, show 23440+40 = 23480 from by decide, show 23440/2 = 11720 from by decide, show 23440/3 = 7813 from by decide, show 23440/4 = 5860 from by decide, show 23440/5 = 4688 from by decide, show 23440/6 = 3906 from by decide, show 23440/7 = 3348 from by decide, show 23440/8 = 2930 from by decide, show 23440/9 = 2604 from by decide, show 23440/10 = 2344 from by decide]
    exact comparison_23440
  · rw [show 8000+40*387 = 23480 from by decide]
    simp only [Row, show 23480+40 = 23520 from by decide, show 23480/2 = 11740 from by decide, show 23480/3 = 7826 from by decide, show 23480/4 = 5870 from by decide, show 23480/5 = 4696 from by decide, show 23480/6 = 3913 from by decide, show 23480/7 = 3354 from by decide, show 23480/8 = 2935 from by decide, show 23480/9 = 2608 from by decide, show 23480/10 = 2348 from by decide]
    exact comparison_23480
  · rw [show 8000+40*388 = 23520 from by decide]
    simp only [Row, show 23520+40 = 23560 from by decide, show 23520/2 = 11760 from by decide, show 23520/3 = 7840 from by decide, show 23520/4 = 5880 from by decide, show 23520/5 = 4704 from by decide, show 23520/6 = 3920 from by decide, show 23520/7 = 3360 from by decide, show 23520/8 = 2940 from by decide, show 23520/9 = 2613 from by decide, show 23520/10 = 2352 from by decide]
    exact comparison_23520
  · rw [show 8000+40*389 = 23560 from by decide]
    simp only [Row, show 23560+40 = 23600 from by decide, show 23560/2 = 11780 from by decide, show 23560/3 = 7853 from by decide, show 23560/4 = 5890 from by decide, show 23560/5 = 4712 from by decide, show 23560/6 = 3926 from by decide, show 23560/7 = 3365 from by decide, show 23560/8 = 2945 from by decide, show 23560/9 = 2617 from by decide, show 23560/10 = 2356 from by decide]
    exact comparison_23560
  · rw [show 8000+40*390 = 23600 from by decide]
    simp only [Row, show 23600+40 = 23640 from by decide, show 23600/2 = 11800 from by decide, show 23600/3 = 7866 from by decide, show 23600/4 = 5900 from by decide, show 23600/5 = 4720 from by decide, show 23600/6 = 3933 from by decide, show 23600/7 = 3371 from by decide, show 23600/8 = 2950 from by decide, show 23600/9 = 2622 from by decide, show 23600/10 = 2360 from by decide]
    exact comparison_23600
  · rw [show 8000+40*391 = 23640 from by decide]
    simp only [Row, show 23640+40 = 23680 from by decide, show 23640/2 = 11820 from by decide, show 23640/3 = 7880 from by decide, show 23640/4 = 5910 from by decide, show 23640/5 = 4728 from by decide, show 23640/6 = 3940 from by decide, show 23640/7 = 3377 from by decide, show 23640/8 = 2955 from by decide, show 23640/9 = 2626 from by decide, show 23640/10 = 2364 from by decide]
    exact comparison_23640
  · rw [show 8000+40*392 = 23680 from by decide]
    simp only [Row, show 23680+40 = 23720 from by decide, show 23680/2 = 11840 from by decide, show 23680/3 = 7893 from by decide, show 23680/4 = 5920 from by decide, show 23680/5 = 4736 from by decide, show 23680/6 = 3946 from by decide, show 23680/7 = 3382 from by decide, show 23680/8 = 2960 from by decide, show 23680/9 = 2631 from by decide, show 23680/10 = 2368 from by decide]
    exact comparison_23680
  · rw [show 8000+40*393 = 23720 from by decide]
    simp only [Row, show 23720+40 = 23760 from by decide, show 23720/2 = 11860 from by decide, show 23720/3 = 7906 from by decide, show 23720/4 = 5930 from by decide, show 23720/5 = 4744 from by decide, show 23720/6 = 3953 from by decide, show 23720/7 = 3388 from by decide, show 23720/8 = 2965 from by decide, show 23720/9 = 2635 from by decide, show 23720/10 = 2372 from by decide]
    exact comparison_23720
  · rw [show 8000+40*394 = 23760 from by decide]
    simp only [Row, show 23760+40 = 23800 from by decide, show 23760/2 = 11880 from by decide, show 23760/3 = 7920 from by decide, show 23760/4 = 5940 from by decide, show 23760/5 = 4752 from by decide, show 23760/6 = 3960 from by decide, show 23760/7 = 3394 from by decide, show 23760/8 = 2970 from by decide, show 23760/9 = 2640 from by decide, show 23760/10 = 2376 from by decide]
    exact comparison_23760
  · rw [show 8000+40*395 = 23800 from by decide]
    simp only [Row, show 23800+40 = 23840 from by decide, show 23800/2 = 11900 from by decide, show 23800/3 = 7933 from by decide, show 23800/4 = 5950 from by decide, show 23800/5 = 4760 from by decide, show 23800/6 = 3966 from by decide, show 23800/7 = 3400 from by decide, show 23800/8 = 2975 from by decide, show 23800/9 = 2644 from by decide, show 23800/10 = 2380 from by decide]
    exact comparison_23800
  · rw [show 8000+40*396 = 23840 from by decide]
    simp only [Row, show 23840+40 = 23880 from by decide, show 23840/2 = 11920 from by decide, show 23840/3 = 7946 from by decide, show 23840/4 = 5960 from by decide, show 23840/5 = 4768 from by decide, show 23840/6 = 3973 from by decide, show 23840/7 = 3405 from by decide, show 23840/8 = 2980 from by decide, show 23840/9 = 2648 from by decide, show 23840/10 = 2384 from by decide]
    exact comparison_23840
  · rw [show 8000+40*397 = 23880 from by decide]
    simp only [Row, show 23880+40 = 23920 from by decide, show 23880/2 = 11940 from by decide, show 23880/3 = 7960 from by decide, show 23880/4 = 5970 from by decide, show 23880/5 = 4776 from by decide, show 23880/6 = 3980 from by decide, show 23880/7 = 3411 from by decide, show 23880/8 = 2985 from by decide, show 23880/9 = 2653 from by decide, show 23880/10 = 2388 from by decide]
    exact comparison_23880
  · rw [show 8000+40*398 = 23920 from by decide]
    simp only [Row, show 23920+40 = 23960 from by decide, show 23920/2 = 11960 from by decide, show 23920/3 = 7973 from by decide, show 23920/4 = 5980 from by decide, show 23920/5 = 4784 from by decide, show 23920/6 = 3986 from by decide, show 23920/7 = 3417 from by decide, show 23920/8 = 2990 from by decide, show 23920/9 = 2657 from by decide, show 23920/10 = 2392 from by decide]
    exact comparison_23920
  · rw [show 8000+40*399 = 23960 from by decide]
    simp only [Row, show 23960+40 = 24000 from by decide, show 23960/2 = 11980 from by decide, show 23960/3 = 7986 from by decide, show 23960/4 = 5990 from by decide, show 23960/5 = 4792 from by decide, show 23960/6 = 3993 from by decide, show 23960/7 = 3422 from by decide, show 23960/8 = 2995 from by decide, show 23960/9 = 2662 from by decide, show 23960/10 = 2396 from by decide]
    exact comparison_23960

private theorem rowGroup_400 (k : ℕ) (h1 : 400 ≤ k) (h2 : k < 450) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*400 = 24000 from by decide]
    simp only [Row, show 24000+40 = 24040 from by decide, show 24000/2 = 12000 from by decide, show 24000/3 = 8000 from by decide, show 24000/4 = 6000 from by decide, show 24000/5 = 4800 from by decide, show 24000/6 = 4000 from by decide, show 24000/7 = 3428 from by decide, show 24000/8 = 3000 from by decide, show 24000/9 = 2666 from by decide, show 24000/10 = 2400 from by decide]
    exact comparison_24000
  · rw [show 8000+40*401 = 24040 from by decide]
    simp only [Row, show 24040+40 = 24080 from by decide, show 24040/2 = 12020 from by decide, show 24040/3 = 8013 from by decide, show 24040/4 = 6010 from by decide, show 24040/5 = 4808 from by decide, show 24040/6 = 4006 from by decide, show 24040/7 = 3434 from by decide, show 24040/8 = 3005 from by decide, show 24040/9 = 2671 from by decide, show 24040/10 = 2404 from by decide]
    exact comparison_24040
  · rw [show 8000+40*402 = 24080 from by decide]
    simp only [Row, show 24080+40 = 24120 from by decide, show 24080/2 = 12040 from by decide, show 24080/3 = 8026 from by decide, show 24080/4 = 6020 from by decide, show 24080/5 = 4816 from by decide, show 24080/6 = 4013 from by decide, show 24080/7 = 3440 from by decide, show 24080/8 = 3010 from by decide, show 24080/9 = 2675 from by decide, show 24080/10 = 2408 from by decide]
    exact comparison_24080
  · rw [show 8000+40*403 = 24120 from by decide]
    simp only [Row, show 24120+40 = 24160 from by decide, show 24120/2 = 12060 from by decide, show 24120/3 = 8040 from by decide, show 24120/4 = 6030 from by decide, show 24120/5 = 4824 from by decide, show 24120/6 = 4020 from by decide, show 24120/7 = 3445 from by decide, show 24120/8 = 3015 from by decide, show 24120/9 = 2680 from by decide, show 24120/10 = 2412 from by decide]
    exact comparison_24120
  · rw [show 8000+40*404 = 24160 from by decide]
    simp only [Row, show 24160+40 = 24200 from by decide, show 24160/2 = 12080 from by decide, show 24160/3 = 8053 from by decide, show 24160/4 = 6040 from by decide, show 24160/5 = 4832 from by decide, show 24160/6 = 4026 from by decide, show 24160/7 = 3451 from by decide, show 24160/8 = 3020 from by decide, show 24160/9 = 2684 from by decide, show 24160/10 = 2416 from by decide]
    exact comparison_24160
  · rw [show 8000+40*405 = 24200 from by decide]
    simp only [Row, show 24200+40 = 24240 from by decide, show 24200/2 = 12100 from by decide, show 24200/3 = 8066 from by decide, show 24200/4 = 6050 from by decide, show 24200/5 = 4840 from by decide, show 24200/6 = 4033 from by decide, show 24200/7 = 3457 from by decide, show 24200/8 = 3025 from by decide, show 24200/9 = 2688 from by decide, show 24200/10 = 2420 from by decide]
    exact comparison_24200
  · rw [show 8000+40*406 = 24240 from by decide]
    simp only [Row, show 24240+40 = 24280 from by decide, show 24240/2 = 12120 from by decide, show 24240/3 = 8080 from by decide, show 24240/4 = 6060 from by decide, show 24240/5 = 4848 from by decide, show 24240/6 = 4040 from by decide, show 24240/7 = 3462 from by decide, show 24240/8 = 3030 from by decide, show 24240/9 = 2693 from by decide, show 24240/10 = 2424 from by decide]
    exact comparison_24240
  · rw [show 8000+40*407 = 24280 from by decide]
    simp only [Row, show 24280+40 = 24320 from by decide, show 24280/2 = 12140 from by decide, show 24280/3 = 8093 from by decide, show 24280/4 = 6070 from by decide, show 24280/5 = 4856 from by decide, show 24280/6 = 4046 from by decide, show 24280/7 = 3468 from by decide, show 24280/8 = 3035 from by decide, show 24280/9 = 2697 from by decide, show 24280/10 = 2428 from by decide]
    exact comparison_24280
  · rw [show 8000+40*408 = 24320 from by decide]
    simp only [Row, show 24320+40 = 24360 from by decide, show 24320/2 = 12160 from by decide, show 24320/3 = 8106 from by decide, show 24320/4 = 6080 from by decide, show 24320/5 = 4864 from by decide, show 24320/6 = 4053 from by decide, show 24320/7 = 3474 from by decide, show 24320/8 = 3040 from by decide, show 24320/9 = 2702 from by decide, show 24320/10 = 2432 from by decide]
    exact comparison_24320
  · rw [show 8000+40*409 = 24360 from by decide]
    simp only [Row, show 24360+40 = 24400 from by decide, show 24360/2 = 12180 from by decide, show 24360/3 = 8120 from by decide, show 24360/4 = 6090 from by decide, show 24360/5 = 4872 from by decide, show 24360/6 = 4060 from by decide, show 24360/7 = 3480 from by decide, show 24360/8 = 3045 from by decide, show 24360/9 = 2706 from by decide, show 24360/10 = 2436 from by decide]
    exact comparison_24360
  · rw [show 8000+40*410 = 24400 from by decide]
    simp only [Row, show 24400+40 = 24440 from by decide, show 24400/2 = 12200 from by decide, show 24400/3 = 8133 from by decide, show 24400/4 = 6100 from by decide, show 24400/5 = 4880 from by decide, show 24400/6 = 4066 from by decide, show 24400/7 = 3485 from by decide, show 24400/8 = 3050 from by decide, show 24400/9 = 2711 from by decide, show 24400/10 = 2440 from by decide]
    exact comparison_24400
  · rw [show 8000+40*411 = 24440 from by decide]
    simp only [Row, show 24440+40 = 24480 from by decide, show 24440/2 = 12220 from by decide, show 24440/3 = 8146 from by decide, show 24440/4 = 6110 from by decide, show 24440/5 = 4888 from by decide, show 24440/6 = 4073 from by decide, show 24440/7 = 3491 from by decide, show 24440/8 = 3055 from by decide, show 24440/9 = 2715 from by decide, show 24440/10 = 2444 from by decide]
    exact comparison_24440
  · rw [show 8000+40*412 = 24480 from by decide]
    simp only [Row, show 24480+40 = 24520 from by decide, show 24480/2 = 12240 from by decide, show 24480/3 = 8160 from by decide, show 24480/4 = 6120 from by decide, show 24480/5 = 4896 from by decide, show 24480/6 = 4080 from by decide, show 24480/7 = 3497 from by decide, show 24480/8 = 3060 from by decide, show 24480/9 = 2720 from by decide, show 24480/10 = 2448 from by decide]
    exact comparison_24480
  · rw [show 8000+40*413 = 24520 from by decide]
    simp only [Row, show 24520+40 = 24560 from by decide, show 24520/2 = 12260 from by decide, show 24520/3 = 8173 from by decide, show 24520/4 = 6130 from by decide, show 24520/5 = 4904 from by decide, show 24520/6 = 4086 from by decide, show 24520/7 = 3502 from by decide, show 24520/8 = 3065 from by decide, show 24520/9 = 2724 from by decide, show 24520/10 = 2452 from by decide]
    exact comparison_24520
  · rw [show 8000+40*414 = 24560 from by decide]
    simp only [Row, show 24560+40 = 24600 from by decide, show 24560/2 = 12280 from by decide, show 24560/3 = 8186 from by decide, show 24560/4 = 6140 from by decide, show 24560/5 = 4912 from by decide, show 24560/6 = 4093 from by decide, show 24560/7 = 3508 from by decide, show 24560/8 = 3070 from by decide, show 24560/9 = 2728 from by decide, show 24560/10 = 2456 from by decide]
    exact comparison_24560
  · rw [show 8000+40*415 = 24600 from by decide]
    simp only [Row, show 24600+40 = 24640 from by decide, show 24600/2 = 12300 from by decide, show 24600/3 = 8200 from by decide, show 24600/4 = 6150 from by decide, show 24600/5 = 4920 from by decide, show 24600/6 = 4100 from by decide, show 24600/7 = 3514 from by decide, show 24600/8 = 3075 from by decide, show 24600/9 = 2733 from by decide, show 24600/10 = 2460 from by decide]
    exact comparison_24600
  · rw [show 8000+40*416 = 24640 from by decide]
    simp only [Row, show 24640+40 = 24680 from by decide, show 24640/2 = 12320 from by decide, show 24640/3 = 8213 from by decide, show 24640/4 = 6160 from by decide, show 24640/5 = 4928 from by decide, show 24640/6 = 4106 from by decide, show 24640/7 = 3520 from by decide, show 24640/8 = 3080 from by decide, show 24640/9 = 2737 from by decide, show 24640/10 = 2464 from by decide]
    exact comparison_24640
  · rw [show 8000+40*417 = 24680 from by decide]
    simp only [Row, show 24680+40 = 24720 from by decide, show 24680/2 = 12340 from by decide, show 24680/3 = 8226 from by decide, show 24680/4 = 6170 from by decide, show 24680/5 = 4936 from by decide, show 24680/6 = 4113 from by decide, show 24680/7 = 3525 from by decide, show 24680/8 = 3085 from by decide, show 24680/9 = 2742 from by decide, show 24680/10 = 2468 from by decide]
    exact comparison_24680
  · rw [show 8000+40*418 = 24720 from by decide]
    simp only [Row, show 24720+40 = 24760 from by decide, show 24720/2 = 12360 from by decide, show 24720/3 = 8240 from by decide, show 24720/4 = 6180 from by decide, show 24720/5 = 4944 from by decide, show 24720/6 = 4120 from by decide, show 24720/7 = 3531 from by decide, show 24720/8 = 3090 from by decide, show 24720/9 = 2746 from by decide, show 24720/10 = 2472 from by decide]
    exact comparison_24720
  · rw [show 8000+40*419 = 24760 from by decide]
    simp only [Row, show 24760+40 = 24800 from by decide, show 24760/2 = 12380 from by decide, show 24760/3 = 8253 from by decide, show 24760/4 = 6190 from by decide, show 24760/5 = 4952 from by decide, show 24760/6 = 4126 from by decide, show 24760/7 = 3537 from by decide, show 24760/8 = 3095 from by decide, show 24760/9 = 2751 from by decide, show 24760/10 = 2476 from by decide]
    exact comparison_24760
  · rw [show 8000+40*420 = 24800 from by decide]
    simp only [Row, show 24800+40 = 24840 from by decide, show 24800/2 = 12400 from by decide, show 24800/3 = 8266 from by decide, show 24800/4 = 6200 from by decide, show 24800/5 = 4960 from by decide, show 24800/6 = 4133 from by decide, show 24800/7 = 3542 from by decide, show 24800/8 = 3100 from by decide, show 24800/9 = 2755 from by decide, show 24800/10 = 2480 from by decide]
    exact comparison_24800
  · rw [show 8000+40*421 = 24840 from by decide]
    simp only [Row, show 24840+40 = 24880 from by decide, show 24840/2 = 12420 from by decide, show 24840/3 = 8280 from by decide, show 24840/4 = 6210 from by decide, show 24840/5 = 4968 from by decide, show 24840/6 = 4140 from by decide, show 24840/7 = 3548 from by decide, show 24840/8 = 3105 from by decide, show 24840/9 = 2760 from by decide, show 24840/10 = 2484 from by decide]
    exact comparison_24840
  · rw [show 8000+40*422 = 24880 from by decide]
    simp only [Row, show 24880+40 = 24920 from by decide, show 24880/2 = 12440 from by decide, show 24880/3 = 8293 from by decide, show 24880/4 = 6220 from by decide, show 24880/5 = 4976 from by decide, show 24880/6 = 4146 from by decide, show 24880/7 = 3554 from by decide, show 24880/8 = 3110 from by decide, show 24880/9 = 2764 from by decide, show 24880/10 = 2488 from by decide]
    exact comparison_24880
  · rw [show 8000+40*423 = 24920 from by decide]
    simp only [Row, show 24920+40 = 24960 from by decide, show 24920/2 = 12460 from by decide, show 24920/3 = 8306 from by decide, show 24920/4 = 6230 from by decide, show 24920/5 = 4984 from by decide, show 24920/6 = 4153 from by decide, show 24920/7 = 3560 from by decide, show 24920/8 = 3115 from by decide, show 24920/9 = 2768 from by decide, show 24920/10 = 2492 from by decide]
    exact comparison_24920
  · rw [show 8000+40*424 = 24960 from by decide]
    simp only [Row, show 24960+40 = 25000 from by decide, show 24960/2 = 12480 from by decide, show 24960/3 = 8320 from by decide, show 24960/4 = 6240 from by decide, show 24960/5 = 4992 from by decide, show 24960/6 = 4160 from by decide, show 24960/7 = 3565 from by decide, show 24960/8 = 3120 from by decide, show 24960/9 = 2773 from by decide, show 24960/10 = 2496 from by decide]
    exact comparison_24960
  · rw [show 8000+40*425 = 25000 from by decide]
    simp only [Row, show 25000+40 = 25040 from by decide, show 25000/2 = 12500 from by decide, show 25000/3 = 8333 from by decide, show 25000/4 = 6250 from by decide, show 25000/5 = 5000 from by decide, show 25000/6 = 4166 from by decide, show 25000/7 = 3571 from by decide, show 25000/8 = 3125 from by decide, show 25000/9 = 2777 from by decide, show 25000/10 = 2500 from by decide]
    exact comparison_25000
  · rw [show 8000+40*426 = 25040 from by decide]
    simp only [Row, show 25040+40 = 25080 from by decide, show 25040/2 = 12520 from by decide, show 25040/3 = 8346 from by decide, show 25040/4 = 6260 from by decide, show 25040/5 = 5008 from by decide, show 25040/6 = 4173 from by decide, show 25040/7 = 3577 from by decide, show 25040/8 = 3130 from by decide, show 25040/9 = 2782 from by decide, show 25040/10 = 2504 from by decide]
    exact comparison_25040
  · rw [show 8000+40*427 = 25080 from by decide]
    simp only [Row, show 25080+40 = 25120 from by decide, show 25080/2 = 12540 from by decide, show 25080/3 = 8360 from by decide, show 25080/4 = 6270 from by decide, show 25080/5 = 5016 from by decide, show 25080/6 = 4180 from by decide, show 25080/7 = 3582 from by decide, show 25080/8 = 3135 from by decide, show 25080/9 = 2786 from by decide, show 25080/10 = 2508 from by decide]
    exact comparison_25080
  · rw [show 8000+40*428 = 25120 from by decide]
    simp only [Row, show 25120+40 = 25160 from by decide, show 25120/2 = 12560 from by decide, show 25120/3 = 8373 from by decide, show 25120/4 = 6280 from by decide, show 25120/5 = 5024 from by decide, show 25120/6 = 4186 from by decide, show 25120/7 = 3588 from by decide, show 25120/8 = 3140 from by decide, show 25120/9 = 2791 from by decide, show 25120/10 = 2512 from by decide]
    exact comparison_25120
  · rw [show 8000+40*429 = 25160 from by decide]
    simp only [Row, show 25160+40 = 25200 from by decide, show 25160/2 = 12580 from by decide, show 25160/3 = 8386 from by decide, show 25160/4 = 6290 from by decide, show 25160/5 = 5032 from by decide, show 25160/6 = 4193 from by decide, show 25160/7 = 3594 from by decide, show 25160/8 = 3145 from by decide, show 25160/9 = 2795 from by decide, show 25160/10 = 2516 from by decide]
    exact comparison_25160
  · rw [show 8000+40*430 = 25200 from by decide]
    simp only [Row, show 25200+40 = 25240 from by decide, show 25200/2 = 12600 from by decide, show 25200/3 = 8400 from by decide, show 25200/4 = 6300 from by decide, show 25200/5 = 5040 from by decide, show 25200/6 = 4200 from by decide, show 25200/7 = 3600 from by decide, show 25200/8 = 3150 from by decide, show 25200/9 = 2800 from by decide, show 25200/10 = 2520 from by decide]
    exact comparison_25200
  · rw [show 8000+40*431 = 25240 from by decide]
    simp only [Row, show 25240+40 = 25280 from by decide, show 25240/2 = 12620 from by decide, show 25240/3 = 8413 from by decide, show 25240/4 = 6310 from by decide, show 25240/5 = 5048 from by decide, show 25240/6 = 4206 from by decide, show 25240/7 = 3605 from by decide, show 25240/8 = 3155 from by decide, show 25240/9 = 2804 from by decide, show 25240/10 = 2524 from by decide]
    exact comparison_25240
  · rw [show 8000+40*432 = 25280 from by decide]
    simp only [Row, show 25280+40 = 25320 from by decide, show 25280/2 = 12640 from by decide, show 25280/3 = 8426 from by decide, show 25280/4 = 6320 from by decide, show 25280/5 = 5056 from by decide, show 25280/6 = 4213 from by decide, show 25280/7 = 3611 from by decide, show 25280/8 = 3160 from by decide, show 25280/9 = 2808 from by decide, show 25280/10 = 2528 from by decide]
    exact comparison_25280
  · rw [show 8000+40*433 = 25320 from by decide]
    simp only [Row, show 25320+40 = 25360 from by decide, show 25320/2 = 12660 from by decide, show 25320/3 = 8440 from by decide, show 25320/4 = 6330 from by decide, show 25320/5 = 5064 from by decide, show 25320/6 = 4220 from by decide, show 25320/7 = 3617 from by decide, show 25320/8 = 3165 from by decide, show 25320/9 = 2813 from by decide, show 25320/10 = 2532 from by decide]
    exact comparison_25320
  · rw [show 8000+40*434 = 25360 from by decide]
    simp only [Row, show 25360+40 = 25400 from by decide, show 25360/2 = 12680 from by decide, show 25360/3 = 8453 from by decide, show 25360/4 = 6340 from by decide, show 25360/5 = 5072 from by decide, show 25360/6 = 4226 from by decide, show 25360/7 = 3622 from by decide, show 25360/8 = 3170 from by decide, show 25360/9 = 2817 from by decide, show 25360/10 = 2536 from by decide]
    exact comparison_25360
  · rw [show 8000+40*435 = 25400 from by decide]
    simp only [Row, show 25400+40 = 25440 from by decide, show 25400/2 = 12700 from by decide, show 25400/3 = 8466 from by decide, show 25400/4 = 6350 from by decide, show 25400/5 = 5080 from by decide, show 25400/6 = 4233 from by decide, show 25400/7 = 3628 from by decide, show 25400/8 = 3175 from by decide, show 25400/9 = 2822 from by decide, show 25400/10 = 2540 from by decide]
    exact comparison_25400
  · rw [show 8000+40*436 = 25440 from by decide]
    simp only [Row, show 25440+40 = 25480 from by decide, show 25440/2 = 12720 from by decide, show 25440/3 = 8480 from by decide, show 25440/4 = 6360 from by decide, show 25440/5 = 5088 from by decide, show 25440/6 = 4240 from by decide, show 25440/7 = 3634 from by decide, show 25440/8 = 3180 from by decide, show 25440/9 = 2826 from by decide, show 25440/10 = 2544 from by decide]
    exact comparison_25440
  · rw [show 8000+40*437 = 25480 from by decide]
    simp only [Row, show 25480+40 = 25520 from by decide, show 25480/2 = 12740 from by decide, show 25480/3 = 8493 from by decide, show 25480/4 = 6370 from by decide, show 25480/5 = 5096 from by decide, show 25480/6 = 4246 from by decide, show 25480/7 = 3640 from by decide, show 25480/8 = 3185 from by decide, show 25480/9 = 2831 from by decide, show 25480/10 = 2548 from by decide]
    exact comparison_25480
  · rw [show 8000+40*438 = 25520 from by decide]
    simp only [Row, show 25520+40 = 25560 from by decide, show 25520/2 = 12760 from by decide, show 25520/3 = 8506 from by decide, show 25520/4 = 6380 from by decide, show 25520/5 = 5104 from by decide, show 25520/6 = 4253 from by decide, show 25520/7 = 3645 from by decide, show 25520/8 = 3190 from by decide, show 25520/9 = 2835 from by decide, show 25520/10 = 2552 from by decide]
    exact comparison_25520
  · rw [show 8000+40*439 = 25560 from by decide]
    simp only [Row, show 25560+40 = 25600 from by decide, show 25560/2 = 12780 from by decide, show 25560/3 = 8520 from by decide, show 25560/4 = 6390 from by decide, show 25560/5 = 5112 from by decide, show 25560/6 = 4260 from by decide, show 25560/7 = 3651 from by decide, show 25560/8 = 3195 from by decide, show 25560/9 = 2840 from by decide, show 25560/10 = 2556 from by decide]
    exact comparison_25560
  · rw [show 8000+40*440 = 25600 from by decide]
    simp only [Row, show 25600+40 = 25640 from by decide, show 25600/2 = 12800 from by decide, show 25600/3 = 8533 from by decide, show 25600/4 = 6400 from by decide, show 25600/5 = 5120 from by decide, show 25600/6 = 4266 from by decide, show 25600/7 = 3657 from by decide, show 25600/8 = 3200 from by decide, show 25600/9 = 2844 from by decide, show 25600/10 = 2560 from by decide]
    exact comparison_25600
  · rw [show 8000+40*441 = 25640 from by decide]
    simp only [Row, show 25640+40 = 25680 from by decide, show 25640/2 = 12820 from by decide, show 25640/3 = 8546 from by decide, show 25640/4 = 6410 from by decide, show 25640/5 = 5128 from by decide, show 25640/6 = 4273 from by decide, show 25640/7 = 3662 from by decide, show 25640/8 = 3205 from by decide, show 25640/9 = 2848 from by decide, show 25640/10 = 2564 from by decide]
    exact comparison_25640
  · rw [show 8000+40*442 = 25680 from by decide]
    simp only [Row, show 25680+40 = 25720 from by decide, show 25680/2 = 12840 from by decide, show 25680/3 = 8560 from by decide, show 25680/4 = 6420 from by decide, show 25680/5 = 5136 from by decide, show 25680/6 = 4280 from by decide, show 25680/7 = 3668 from by decide, show 25680/8 = 3210 from by decide, show 25680/9 = 2853 from by decide, show 25680/10 = 2568 from by decide]
    exact comparison_25680
  · rw [show 8000+40*443 = 25720 from by decide]
    simp only [Row, show 25720+40 = 25760 from by decide, show 25720/2 = 12860 from by decide, show 25720/3 = 8573 from by decide, show 25720/4 = 6430 from by decide, show 25720/5 = 5144 from by decide, show 25720/6 = 4286 from by decide, show 25720/7 = 3674 from by decide, show 25720/8 = 3215 from by decide, show 25720/9 = 2857 from by decide, show 25720/10 = 2572 from by decide]
    exact comparison_25720
  · rw [show 8000+40*444 = 25760 from by decide]
    simp only [Row, show 25760+40 = 25800 from by decide, show 25760/2 = 12880 from by decide, show 25760/3 = 8586 from by decide, show 25760/4 = 6440 from by decide, show 25760/5 = 5152 from by decide, show 25760/6 = 4293 from by decide, show 25760/7 = 3680 from by decide, show 25760/8 = 3220 from by decide, show 25760/9 = 2862 from by decide, show 25760/10 = 2576 from by decide]
    exact comparison_25760
  · rw [show 8000+40*445 = 25800 from by decide]
    simp only [Row, show 25800+40 = 25840 from by decide, show 25800/2 = 12900 from by decide, show 25800/3 = 8600 from by decide, show 25800/4 = 6450 from by decide, show 25800/5 = 5160 from by decide, show 25800/6 = 4300 from by decide, show 25800/7 = 3685 from by decide, show 25800/8 = 3225 from by decide, show 25800/9 = 2866 from by decide, show 25800/10 = 2580 from by decide]
    exact comparison_25800
  · rw [show 8000+40*446 = 25840 from by decide]
    simp only [Row, show 25840+40 = 25880 from by decide, show 25840/2 = 12920 from by decide, show 25840/3 = 8613 from by decide, show 25840/4 = 6460 from by decide, show 25840/5 = 5168 from by decide, show 25840/6 = 4306 from by decide, show 25840/7 = 3691 from by decide, show 25840/8 = 3230 from by decide, show 25840/9 = 2871 from by decide, show 25840/10 = 2584 from by decide]
    exact comparison_25840
  · rw [show 8000+40*447 = 25880 from by decide]
    simp only [Row, show 25880+40 = 25920 from by decide, show 25880/2 = 12940 from by decide, show 25880/3 = 8626 from by decide, show 25880/4 = 6470 from by decide, show 25880/5 = 5176 from by decide, show 25880/6 = 4313 from by decide, show 25880/7 = 3697 from by decide, show 25880/8 = 3235 from by decide, show 25880/9 = 2875 from by decide, show 25880/10 = 2588 from by decide]
    exact comparison_25880
  · rw [show 8000+40*448 = 25920 from by decide]
    simp only [Row, show 25920+40 = 25960 from by decide, show 25920/2 = 12960 from by decide, show 25920/3 = 8640 from by decide, show 25920/4 = 6480 from by decide, show 25920/5 = 5184 from by decide, show 25920/6 = 4320 from by decide, show 25920/7 = 3702 from by decide, show 25920/8 = 3240 from by decide, show 25920/9 = 2880 from by decide, show 25920/10 = 2592 from by decide]
    exact comparison_25920
  · rw [show 8000+40*449 = 25960 from by decide]
    simp only [Row, show 25960+40 = 26000 from by decide, show 25960/2 = 12980 from by decide, show 25960/3 = 8653 from by decide, show 25960/4 = 6490 from by decide, show 25960/5 = 5192 from by decide, show 25960/6 = 4326 from by decide, show 25960/7 = 3708 from by decide, show 25960/8 = 3245 from by decide, show 25960/9 = 2884 from by decide, show 25960/10 = 2596 from by decide]
    exact comparison_25960

private theorem rowGroup_450 (k : ℕ) (h1 : 450 ≤ k) (h2 : k < 500) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*450 = 26000 from by decide]
    simp only [Row, show 26000+40 = 26040 from by decide, show 26000/2 = 13000 from by decide, show 26000/3 = 8666 from by decide, show 26000/4 = 6500 from by decide, show 26000/5 = 5200 from by decide, show 26000/6 = 4333 from by decide, show 26000/7 = 3714 from by decide, show 26000/8 = 3250 from by decide, show 26000/9 = 2888 from by decide, show 26000/10 = 2600 from by decide]
    exact comparison_26000
  · rw [show 8000+40*451 = 26040 from by decide]
    simp only [Row, show 26040+40 = 26080 from by decide, show 26040/2 = 13020 from by decide, show 26040/3 = 8680 from by decide, show 26040/4 = 6510 from by decide, show 26040/5 = 5208 from by decide, show 26040/6 = 4340 from by decide, show 26040/7 = 3720 from by decide, show 26040/8 = 3255 from by decide, show 26040/9 = 2893 from by decide, show 26040/10 = 2604 from by decide]
    exact comparison_26040
  · rw [show 8000+40*452 = 26080 from by decide]
    simp only [Row, show 26080+40 = 26120 from by decide, show 26080/2 = 13040 from by decide, show 26080/3 = 8693 from by decide, show 26080/4 = 6520 from by decide, show 26080/5 = 5216 from by decide, show 26080/6 = 4346 from by decide, show 26080/7 = 3725 from by decide, show 26080/8 = 3260 from by decide, show 26080/9 = 2897 from by decide, show 26080/10 = 2608 from by decide]
    exact comparison_26080
  · rw [show 8000+40*453 = 26120 from by decide]
    simp only [Row, show 26120+40 = 26160 from by decide, show 26120/2 = 13060 from by decide, show 26120/3 = 8706 from by decide, show 26120/4 = 6530 from by decide, show 26120/5 = 5224 from by decide, show 26120/6 = 4353 from by decide, show 26120/7 = 3731 from by decide, show 26120/8 = 3265 from by decide, show 26120/9 = 2902 from by decide, show 26120/10 = 2612 from by decide]
    exact comparison_26120
  · rw [show 8000+40*454 = 26160 from by decide]
    simp only [Row, show 26160+40 = 26200 from by decide, show 26160/2 = 13080 from by decide, show 26160/3 = 8720 from by decide, show 26160/4 = 6540 from by decide, show 26160/5 = 5232 from by decide, show 26160/6 = 4360 from by decide, show 26160/7 = 3737 from by decide, show 26160/8 = 3270 from by decide, show 26160/9 = 2906 from by decide, show 26160/10 = 2616 from by decide]
    exact comparison_26160
  · rw [show 8000+40*455 = 26200 from by decide]
    simp only [Row, show 26200+40 = 26240 from by decide, show 26200/2 = 13100 from by decide, show 26200/3 = 8733 from by decide, show 26200/4 = 6550 from by decide, show 26200/5 = 5240 from by decide, show 26200/6 = 4366 from by decide, show 26200/7 = 3742 from by decide, show 26200/8 = 3275 from by decide, show 26200/9 = 2911 from by decide, show 26200/10 = 2620 from by decide]
    exact comparison_26200
  · rw [show 8000+40*456 = 26240 from by decide]
    simp only [Row, show 26240+40 = 26280 from by decide, show 26240/2 = 13120 from by decide, show 26240/3 = 8746 from by decide, show 26240/4 = 6560 from by decide, show 26240/5 = 5248 from by decide, show 26240/6 = 4373 from by decide, show 26240/7 = 3748 from by decide, show 26240/8 = 3280 from by decide, show 26240/9 = 2915 from by decide, show 26240/10 = 2624 from by decide]
    exact comparison_26240
  · rw [show 8000+40*457 = 26280 from by decide]
    simp only [Row, show 26280+40 = 26320 from by decide, show 26280/2 = 13140 from by decide, show 26280/3 = 8760 from by decide, show 26280/4 = 6570 from by decide, show 26280/5 = 5256 from by decide, show 26280/6 = 4380 from by decide, show 26280/7 = 3754 from by decide, show 26280/8 = 3285 from by decide, show 26280/9 = 2920 from by decide, show 26280/10 = 2628 from by decide]
    exact comparison_26280
  · rw [show 8000+40*458 = 26320 from by decide]
    simp only [Row, show 26320+40 = 26360 from by decide, show 26320/2 = 13160 from by decide, show 26320/3 = 8773 from by decide, show 26320/4 = 6580 from by decide, show 26320/5 = 5264 from by decide, show 26320/6 = 4386 from by decide, show 26320/7 = 3760 from by decide, show 26320/8 = 3290 from by decide, show 26320/9 = 2924 from by decide, show 26320/10 = 2632 from by decide]
    exact comparison_26320
  · rw [show 8000+40*459 = 26360 from by decide]
    simp only [Row, show 26360+40 = 26400 from by decide, show 26360/2 = 13180 from by decide, show 26360/3 = 8786 from by decide, show 26360/4 = 6590 from by decide, show 26360/5 = 5272 from by decide, show 26360/6 = 4393 from by decide, show 26360/7 = 3765 from by decide, show 26360/8 = 3295 from by decide, show 26360/9 = 2928 from by decide, show 26360/10 = 2636 from by decide]
    exact comparison_26360
  · rw [show 8000+40*460 = 26400 from by decide]
    simp only [Row, show 26400+40 = 26440 from by decide, show 26400/2 = 13200 from by decide, show 26400/3 = 8800 from by decide, show 26400/4 = 6600 from by decide, show 26400/5 = 5280 from by decide, show 26400/6 = 4400 from by decide, show 26400/7 = 3771 from by decide, show 26400/8 = 3300 from by decide, show 26400/9 = 2933 from by decide, show 26400/10 = 2640 from by decide]
    exact comparison_26400
  · rw [show 8000+40*461 = 26440 from by decide]
    simp only [Row, show 26440+40 = 26480 from by decide, show 26440/2 = 13220 from by decide, show 26440/3 = 8813 from by decide, show 26440/4 = 6610 from by decide, show 26440/5 = 5288 from by decide, show 26440/6 = 4406 from by decide, show 26440/7 = 3777 from by decide, show 26440/8 = 3305 from by decide, show 26440/9 = 2937 from by decide, show 26440/10 = 2644 from by decide]
    exact comparison_26440
  · rw [show 8000+40*462 = 26480 from by decide]
    simp only [Row, show 26480+40 = 26520 from by decide, show 26480/2 = 13240 from by decide, show 26480/3 = 8826 from by decide, show 26480/4 = 6620 from by decide, show 26480/5 = 5296 from by decide, show 26480/6 = 4413 from by decide, show 26480/7 = 3782 from by decide, show 26480/8 = 3310 from by decide, show 26480/9 = 2942 from by decide, show 26480/10 = 2648 from by decide]
    exact comparison_26480
  · rw [show 8000+40*463 = 26520 from by decide]
    simp only [Row, show 26520+40 = 26560 from by decide, show 26520/2 = 13260 from by decide, show 26520/3 = 8840 from by decide, show 26520/4 = 6630 from by decide, show 26520/5 = 5304 from by decide, show 26520/6 = 4420 from by decide, show 26520/7 = 3788 from by decide, show 26520/8 = 3315 from by decide, show 26520/9 = 2946 from by decide, show 26520/10 = 2652 from by decide]
    exact comparison_26520
  · rw [show 8000+40*464 = 26560 from by decide]
    simp only [Row, show 26560+40 = 26600 from by decide, show 26560/2 = 13280 from by decide, show 26560/3 = 8853 from by decide, show 26560/4 = 6640 from by decide, show 26560/5 = 5312 from by decide, show 26560/6 = 4426 from by decide, show 26560/7 = 3794 from by decide, show 26560/8 = 3320 from by decide, show 26560/9 = 2951 from by decide, show 26560/10 = 2656 from by decide]
    exact comparison_26560
  · rw [show 8000+40*465 = 26600 from by decide]
    simp only [Row, show 26600+40 = 26640 from by decide, show 26600/2 = 13300 from by decide, show 26600/3 = 8866 from by decide, show 26600/4 = 6650 from by decide, show 26600/5 = 5320 from by decide, show 26600/6 = 4433 from by decide, show 26600/7 = 3800 from by decide, show 26600/8 = 3325 from by decide, show 26600/9 = 2955 from by decide, show 26600/10 = 2660 from by decide]
    exact comparison_26600
  · rw [show 8000+40*466 = 26640 from by decide]
    simp only [Row, show 26640+40 = 26680 from by decide, show 26640/2 = 13320 from by decide, show 26640/3 = 8880 from by decide, show 26640/4 = 6660 from by decide, show 26640/5 = 5328 from by decide, show 26640/6 = 4440 from by decide, show 26640/7 = 3805 from by decide, show 26640/8 = 3330 from by decide, show 26640/9 = 2960 from by decide, show 26640/10 = 2664 from by decide]
    exact comparison_26640
  · rw [show 8000+40*467 = 26680 from by decide]
    simp only [Row, show 26680+40 = 26720 from by decide, show 26680/2 = 13340 from by decide, show 26680/3 = 8893 from by decide, show 26680/4 = 6670 from by decide, show 26680/5 = 5336 from by decide, show 26680/6 = 4446 from by decide, show 26680/7 = 3811 from by decide, show 26680/8 = 3335 from by decide, show 26680/9 = 2964 from by decide, show 26680/10 = 2668 from by decide]
    exact comparison_26680
  · rw [show 8000+40*468 = 26720 from by decide]
    simp only [Row, show 26720+40 = 26760 from by decide, show 26720/2 = 13360 from by decide, show 26720/3 = 8906 from by decide, show 26720/4 = 6680 from by decide, show 26720/5 = 5344 from by decide, show 26720/6 = 4453 from by decide, show 26720/7 = 3817 from by decide, show 26720/8 = 3340 from by decide, show 26720/9 = 2968 from by decide, show 26720/10 = 2672 from by decide]
    exact comparison_26720
  · rw [show 8000+40*469 = 26760 from by decide]
    simp only [Row, show 26760+40 = 26800 from by decide, show 26760/2 = 13380 from by decide, show 26760/3 = 8920 from by decide, show 26760/4 = 6690 from by decide, show 26760/5 = 5352 from by decide, show 26760/6 = 4460 from by decide, show 26760/7 = 3822 from by decide, show 26760/8 = 3345 from by decide, show 26760/9 = 2973 from by decide, show 26760/10 = 2676 from by decide]
    exact comparison_26760
  · rw [show 8000+40*470 = 26800 from by decide]
    simp only [Row, show 26800+40 = 26840 from by decide, show 26800/2 = 13400 from by decide, show 26800/3 = 8933 from by decide, show 26800/4 = 6700 from by decide, show 26800/5 = 5360 from by decide, show 26800/6 = 4466 from by decide, show 26800/7 = 3828 from by decide, show 26800/8 = 3350 from by decide, show 26800/9 = 2977 from by decide, show 26800/10 = 2680 from by decide]
    exact comparison_26800
  · rw [show 8000+40*471 = 26840 from by decide]
    simp only [Row, show 26840+40 = 26880 from by decide, show 26840/2 = 13420 from by decide, show 26840/3 = 8946 from by decide, show 26840/4 = 6710 from by decide, show 26840/5 = 5368 from by decide, show 26840/6 = 4473 from by decide, show 26840/7 = 3834 from by decide, show 26840/8 = 3355 from by decide, show 26840/9 = 2982 from by decide, show 26840/10 = 2684 from by decide]
    exact comparison_26840
  · rw [show 8000+40*472 = 26880 from by decide]
    simp only [Row, show 26880+40 = 26920 from by decide, show 26880/2 = 13440 from by decide, show 26880/3 = 8960 from by decide, show 26880/4 = 6720 from by decide, show 26880/5 = 5376 from by decide, show 26880/6 = 4480 from by decide, show 26880/7 = 3840 from by decide, show 26880/8 = 3360 from by decide, show 26880/9 = 2986 from by decide, show 26880/10 = 2688 from by decide]
    exact comparison_26880
  · rw [show 8000+40*473 = 26920 from by decide]
    simp only [Row, show 26920+40 = 26960 from by decide, show 26920/2 = 13460 from by decide, show 26920/3 = 8973 from by decide, show 26920/4 = 6730 from by decide, show 26920/5 = 5384 from by decide, show 26920/6 = 4486 from by decide, show 26920/7 = 3845 from by decide, show 26920/8 = 3365 from by decide, show 26920/9 = 2991 from by decide, show 26920/10 = 2692 from by decide]
    exact comparison_26920
  · rw [show 8000+40*474 = 26960 from by decide]
    simp only [Row, show 26960+40 = 27000 from by decide, show 26960/2 = 13480 from by decide, show 26960/3 = 8986 from by decide, show 26960/4 = 6740 from by decide, show 26960/5 = 5392 from by decide, show 26960/6 = 4493 from by decide, show 26960/7 = 3851 from by decide, show 26960/8 = 3370 from by decide, show 26960/9 = 2995 from by decide, show 26960/10 = 2696 from by decide]
    exact comparison_26960
  · rw [show 8000+40*475 = 27000 from by decide]
    simp only [Row, show 27000+40 = 27040 from by decide, show 27000/2 = 13500 from by decide, show 27000/3 = 9000 from by decide, show 27000/4 = 6750 from by decide, show 27000/5 = 5400 from by decide, show 27000/6 = 4500 from by decide, show 27000/7 = 3857 from by decide, show 27000/8 = 3375 from by decide, show 27000/9 = 3000 from by decide, show 27000/10 = 2700 from by decide]
    exact comparison_27000
  · rw [show 8000+40*476 = 27040 from by decide]
    simp only [Row, show 27040+40 = 27080 from by decide, show 27040/2 = 13520 from by decide, show 27040/3 = 9013 from by decide, show 27040/4 = 6760 from by decide, show 27040/5 = 5408 from by decide, show 27040/6 = 4506 from by decide, show 27040/7 = 3862 from by decide, show 27040/8 = 3380 from by decide, show 27040/9 = 3004 from by decide, show 27040/10 = 2704 from by decide]
    exact comparison_27040
  · rw [show 8000+40*477 = 27080 from by decide]
    simp only [Row, show 27080+40 = 27120 from by decide, show 27080/2 = 13540 from by decide, show 27080/3 = 9026 from by decide, show 27080/4 = 6770 from by decide, show 27080/5 = 5416 from by decide, show 27080/6 = 4513 from by decide, show 27080/7 = 3868 from by decide, show 27080/8 = 3385 from by decide, show 27080/9 = 3008 from by decide, show 27080/10 = 2708 from by decide]
    exact comparison_27080
  · rw [show 8000+40*478 = 27120 from by decide]
    simp only [Row, show 27120+40 = 27160 from by decide, show 27120/2 = 13560 from by decide, show 27120/3 = 9040 from by decide, show 27120/4 = 6780 from by decide, show 27120/5 = 5424 from by decide, show 27120/6 = 4520 from by decide, show 27120/7 = 3874 from by decide, show 27120/8 = 3390 from by decide, show 27120/9 = 3013 from by decide, show 27120/10 = 2712 from by decide]
    exact comparison_27120
  · rw [show 8000+40*479 = 27160 from by decide]
    simp only [Row, show 27160+40 = 27200 from by decide, show 27160/2 = 13580 from by decide, show 27160/3 = 9053 from by decide, show 27160/4 = 6790 from by decide, show 27160/5 = 5432 from by decide, show 27160/6 = 4526 from by decide, show 27160/7 = 3880 from by decide, show 27160/8 = 3395 from by decide, show 27160/9 = 3017 from by decide, show 27160/10 = 2716 from by decide]
    exact comparison_27160
  · rw [show 8000+40*480 = 27200 from by decide]
    simp only [Row, show 27200+40 = 27240 from by decide, show 27200/2 = 13600 from by decide, show 27200/3 = 9066 from by decide, show 27200/4 = 6800 from by decide, show 27200/5 = 5440 from by decide, show 27200/6 = 4533 from by decide, show 27200/7 = 3885 from by decide, show 27200/8 = 3400 from by decide, show 27200/9 = 3022 from by decide, show 27200/10 = 2720 from by decide]
    exact comparison_27200
  · rw [show 8000+40*481 = 27240 from by decide]
    simp only [Row, show 27240+40 = 27280 from by decide, show 27240/2 = 13620 from by decide, show 27240/3 = 9080 from by decide, show 27240/4 = 6810 from by decide, show 27240/5 = 5448 from by decide, show 27240/6 = 4540 from by decide, show 27240/7 = 3891 from by decide, show 27240/8 = 3405 from by decide, show 27240/9 = 3026 from by decide, show 27240/10 = 2724 from by decide]
    exact comparison_27240
  · rw [show 8000+40*482 = 27280 from by decide]
    simp only [Row, show 27280+40 = 27320 from by decide, show 27280/2 = 13640 from by decide, show 27280/3 = 9093 from by decide, show 27280/4 = 6820 from by decide, show 27280/5 = 5456 from by decide, show 27280/6 = 4546 from by decide, show 27280/7 = 3897 from by decide, show 27280/8 = 3410 from by decide, show 27280/9 = 3031 from by decide, show 27280/10 = 2728 from by decide]
    exact comparison_27280
  · rw [show 8000+40*483 = 27320 from by decide]
    simp only [Row, show 27320+40 = 27360 from by decide, show 27320/2 = 13660 from by decide, show 27320/3 = 9106 from by decide, show 27320/4 = 6830 from by decide, show 27320/5 = 5464 from by decide, show 27320/6 = 4553 from by decide, show 27320/7 = 3902 from by decide, show 27320/8 = 3415 from by decide, show 27320/9 = 3035 from by decide, show 27320/10 = 2732 from by decide]
    exact comparison_27320
  · rw [show 8000+40*484 = 27360 from by decide]
    simp only [Row, show 27360+40 = 27400 from by decide, show 27360/2 = 13680 from by decide, show 27360/3 = 9120 from by decide, show 27360/4 = 6840 from by decide, show 27360/5 = 5472 from by decide, show 27360/6 = 4560 from by decide, show 27360/7 = 3908 from by decide, show 27360/8 = 3420 from by decide, show 27360/9 = 3040 from by decide, show 27360/10 = 2736 from by decide]
    exact comparison_27360
  · rw [show 8000+40*485 = 27400 from by decide]
    simp only [Row, show 27400+40 = 27440 from by decide, show 27400/2 = 13700 from by decide, show 27400/3 = 9133 from by decide, show 27400/4 = 6850 from by decide, show 27400/5 = 5480 from by decide, show 27400/6 = 4566 from by decide, show 27400/7 = 3914 from by decide, show 27400/8 = 3425 from by decide, show 27400/9 = 3044 from by decide, show 27400/10 = 2740 from by decide]
    exact comparison_27400
  · rw [show 8000+40*486 = 27440 from by decide]
    simp only [Row, show 27440+40 = 27480 from by decide, show 27440/2 = 13720 from by decide, show 27440/3 = 9146 from by decide, show 27440/4 = 6860 from by decide, show 27440/5 = 5488 from by decide, show 27440/6 = 4573 from by decide, show 27440/7 = 3920 from by decide, show 27440/8 = 3430 from by decide, show 27440/9 = 3048 from by decide, show 27440/10 = 2744 from by decide]
    exact comparison_27440
  · rw [show 8000+40*487 = 27480 from by decide]
    simp only [Row, show 27480+40 = 27520 from by decide, show 27480/2 = 13740 from by decide, show 27480/3 = 9160 from by decide, show 27480/4 = 6870 from by decide, show 27480/5 = 5496 from by decide, show 27480/6 = 4580 from by decide, show 27480/7 = 3925 from by decide, show 27480/8 = 3435 from by decide, show 27480/9 = 3053 from by decide, show 27480/10 = 2748 from by decide]
    exact comparison_27480
  · rw [show 8000+40*488 = 27520 from by decide]
    simp only [Row, show 27520+40 = 27560 from by decide, show 27520/2 = 13760 from by decide, show 27520/3 = 9173 from by decide, show 27520/4 = 6880 from by decide, show 27520/5 = 5504 from by decide, show 27520/6 = 4586 from by decide, show 27520/7 = 3931 from by decide, show 27520/8 = 3440 from by decide, show 27520/9 = 3057 from by decide, show 27520/10 = 2752 from by decide]
    exact comparison_27520
  · rw [show 8000+40*489 = 27560 from by decide]
    simp only [Row, show 27560+40 = 27600 from by decide, show 27560/2 = 13780 from by decide, show 27560/3 = 9186 from by decide, show 27560/4 = 6890 from by decide, show 27560/5 = 5512 from by decide, show 27560/6 = 4593 from by decide, show 27560/7 = 3937 from by decide, show 27560/8 = 3445 from by decide, show 27560/9 = 3062 from by decide, show 27560/10 = 2756 from by decide]
    exact comparison_27560
  · rw [show 8000+40*490 = 27600 from by decide]
    simp only [Row, show 27600+40 = 27640 from by decide, show 27600/2 = 13800 from by decide, show 27600/3 = 9200 from by decide, show 27600/4 = 6900 from by decide, show 27600/5 = 5520 from by decide, show 27600/6 = 4600 from by decide, show 27600/7 = 3942 from by decide, show 27600/8 = 3450 from by decide, show 27600/9 = 3066 from by decide, show 27600/10 = 2760 from by decide]
    exact comparison_27600
  · rw [show 8000+40*491 = 27640 from by decide]
    simp only [Row, show 27640+40 = 27680 from by decide, show 27640/2 = 13820 from by decide, show 27640/3 = 9213 from by decide, show 27640/4 = 6910 from by decide, show 27640/5 = 5528 from by decide, show 27640/6 = 4606 from by decide, show 27640/7 = 3948 from by decide, show 27640/8 = 3455 from by decide, show 27640/9 = 3071 from by decide, show 27640/10 = 2764 from by decide]
    exact comparison_27640
  · rw [show 8000+40*492 = 27680 from by decide]
    simp only [Row, show 27680+40 = 27720 from by decide, show 27680/2 = 13840 from by decide, show 27680/3 = 9226 from by decide, show 27680/4 = 6920 from by decide, show 27680/5 = 5536 from by decide, show 27680/6 = 4613 from by decide, show 27680/7 = 3954 from by decide, show 27680/8 = 3460 from by decide, show 27680/9 = 3075 from by decide, show 27680/10 = 2768 from by decide]
    exact comparison_27680
  · rw [show 8000+40*493 = 27720 from by decide]
    simp only [Row, show 27720+40 = 27760 from by decide, show 27720/2 = 13860 from by decide, show 27720/3 = 9240 from by decide, show 27720/4 = 6930 from by decide, show 27720/5 = 5544 from by decide, show 27720/6 = 4620 from by decide, show 27720/7 = 3960 from by decide, show 27720/8 = 3465 from by decide, show 27720/9 = 3080 from by decide, show 27720/10 = 2772 from by decide]
    exact comparison_27720
  · rw [show 8000+40*494 = 27760 from by decide]
    simp only [Row, show 27760+40 = 27800 from by decide, show 27760/2 = 13880 from by decide, show 27760/3 = 9253 from by decide, show 27760/4 = 6940 from by decide, show 27760/5 = 5552 from by decide, show 27760/6 = 4626 from by decide, show 27760/7 = 3965 from by decide, show 27760/8 = 3470 from by decide, show 27760/9 = 3084 from by decide, show 27760/10 = 2776 from by decide]
    exact comparison_27760
  · rw [show 8000+40*495 = 27800 from by decide]
    simp only [Row, show 27800+40 = 27840 from by decide, show 27800/2 = 13900 from by decide, show 27800/3 = 9266 from by decide, show 27800/4 = 6950 from by decide, show 27800/5 = 5560 from by decide, show 27800/6 = 4633 from by decide, show 27800/7 = 3971 from by decide, show 27800/8 = 3475 from by decide, show 27800/9 = 3088 from by decide, show 27800/10 = 2780 from by decide]
    exact comparison_27800
  · rw [show 8000+40*496 = 27840 from by decide]
    simp only [Row, show 27840+40 = 27880 from by decide, show 27840/2 = 13920 from by decide, show 27840/3 = 9280 from by decide, show 27840/4 = 6960 from by decide, show 27840/5 = 5568 from by decide, show 27840/6 = 4640 from by decide, show 27840/7 = 3977 from by decide, show 27840/8 = 3480 from by decide, show 27840/9 = 3093 from by decide, show 27840/10 = 2784 from by decide]
    exact comparison_27840
  · rw [show 8000+40*497 = 27880 from by decide]
    simp only [Row, show 27880+40 = 27920 from by decide, show 27880/2 = 13940 from by decide, show 27880/3 = 9293 from by decide, show 27880/4 = 6970 from by decide, show 27880/5 = 5576 from by decide, show 27880/6 = 4646 from by decide, show 27880/7 = 3982 from by decide, show 27880/8 = 3485 from by decide, show 27880/9 = 3097 from by decide, show 27880/10 = 2788 from by decide]
    exact comparison_27880
  · rw [show 8000+40*498 = 27920 from by decide]
    simp only [Row, show 27920+40 = 27960 from by decide, show 27920/2 = 13960 from by decide, show 27920/3 = 9306 from by decide, show 27920/4 = 6980 from by decide, show 27920/5 = 5584 from by decide, show 27920/6 = 4653 from by decide, show 27920/7 = 3988 from by decide, show 27920/8 = 3490 from by decide, show 27920/9 = 3102 from by decide, show 27920/10 = 2792 from by decide]
    exact comparison_27920
  · rw [show 8000+40*499 = 27960 from by decide]
    simp only [Row, show 27960+40 = 28000 from by decide, show 27960/2 = 13980 from by decide, show 27960/3 = 9320 from by decide, show 27960/4 = 6990 from by decide, show 27960/5 = 5592 from by decide, show 27960/6 = 4660 from by decide, show 27960/7 = 3994 from by decide, show 27960/8 = 3495 from by decide, show 27960/9 = 3106 from by decide, show 27960/10 = 2796 from by decide]
    exact comparison_27960

private theorem rowGroup_500 (k : ℕ) (h1 : 500 ≤ k) (h2 : k < 550) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*500 = 28000 from by decide]
    simp only [Row, show 28000+40 = 28040 from by decide, show 28000/2 = 14000 from by decide, show 28000/3 = 9333 from by decide, show 28000/4 = 7000 from by decide, show 28000/5 = 5600 from by decide, show 28000/6 = 4666 from by decide, show 28000/7 = 4000 from by decide, show 28000/8 = 3500 from by decide, show 28000/9 = 3111 from by decide, show 28000/10 = 2800 from by decide]
    exact comparison_28000
  · rw [show 8000+40*501 = 28040 from by decide]
    simp only [Row, show 28040+40 = 28080 from by decide, show 28040/2 = 14020 from by decide, show 28040/3 = 9346 from by decide, show 28040/4 = 7010 from by decide, show 28040/5 = 5608 from by decide, show 28040/6 = 4673 from by decide, show 28040/7 = 4005 from by decide, show 28040/8 = 3505 from by decide, show 28040/9 = 3115 from by decide, show 28040/10 = 2804 from by decide]
    exact comparison_28040
  · rw [show 8000+40*502 = 28080 from by decide]
    simp only [Row, show 28080+40 = 28120 from by decide, show 28080/2 = 14040 from by decide, show 28080/3 = 9360 from by decide, show 28080/4 = 7020 from by decide, show 28080/5 = 5616 from by decide, show 28080/6 = 4680 from by decide, show 28080/7 = 4011 from by decide, show 28080/8 = 3510 from by decide, show 28080/9 = 3120 from by decide, show 28080/10 = 2808 from by decide]
    exact comparison_28080
  · rw [show 8000+40*503 = 28120 from by decide]
    simp only [Row, show 28120+40 = 28160 from by decide, show 28120/2 = 14060 from by decide, show 28120/3 = 9373 from by decide, show 28120/4 = 7030 from by decide, show 28120/5 = 5624 from by decide, show 28120/6 = 4686 from by decide, show 28120/7 = 4017 from by decide, show 28120/8 = 3515 from by decide, show 28120/9 = 3124 from by decide, show 28120/10 = 2812 from by decide]
    exact comparison_28120
  · rw [show 8000+40*504 = 28160 from by decide]
    simp only [Row, show 28160+40 = 28200 from by decide, show 28160/2 = 14080 from by decide, show 28160/3 = 9386 from by decide, show 28160/4 = 7040 from by decide, show 28160/5 = 5632 from by decide, show 28160/6 = 4693 from by decide, show 28160/7 = 4022 from by decide, show 28160/8 = 3520 from by decide, show 28160/9 = 3128 from by decide, show 28160/10 = 2816 from by decide]
    exact comparison_28160
  · rw [show 8000+40*505 = 28200 from by decide]
    simp only [Row, show 28200+40 = 28240 from by decide, show 28200/2 = 14100 from by decide, show 28200/3 = 9400 from by decide, show 28200/4 = 7050 from by decide, show 28200/5 = 5640 from by decide, show 28200/6 = 4700 from by decide, show 28200/7 = 4028 from by decide, show 28200/8 = 3525 from by decide, show 28200/9 = 3133 from by decide, show 28200/10 = 2820 from by decide]
    exact comparison_28200
  · rw [show 8000+40*506 = 28240 from by decide]
    simp only [Row, show 28240+40 = 28280 from by decide, show 28240/2 = 14120 from by decide, show 28240/3 = 9413 from by decide, show 28240/4 = 7060 from by decide, show 28240/5 = 5648 from by decide, show 28240/6 = 4706 from by decide, show 28240/7 = 4034 from by decide, show 28240/8 = 3530 from by decide, show 28240/9 = 3137 from by decide, show 28240/10 = 2824 from by decide]
    exact comparison_28240
  · rw [show 8000+40*507 = 28280 from by decide]
    simp only [Row, show 28280+40 = 28320 from by decide, show 28280/2 = 14140 from by decide, show 28280/3 = 9426 from by decide, show 28280/4 = 7070 from by decide, show 28280/5 = 5656 from by decide, show 28280/6 = 4713 from by decide, show 28280/7 = 4040 from by decide, show 28280/8 = 3535 from by decide, show 28280/9 = 3142 from by decide, show 28280/10 = 2828 from by decide]
    exact comparison_28280
  · rw [show 8000+40*508 = 28320 from by decide]
    simp only [Row, show 28320+40 = 28360 from by decide, show 28320/2 = 14160 from by decide, show 28320/3 = 9440 from by decide, show 28320/4 = 7080 from by decide, show 28320/5 = 5664 from by decide, show 28320/6 = 4720 from by decide, show 28320/7 = 4045 from by decide, show 28320/8 = 3540 from by decide, show 28320/9 = 3146 from by decide, show 28320/10 = 2832 from by decide]
    exact comparison_28320
  · rw [show 8000+40*509 = 28360 from by decide]
    simp only [Row, show 28360+40 = 28400 from by decide, show 28360/2 = 14180 from by decide, show 28360/3 = 9453 from by decide, show 28360/4 = 7090 from by decide, show 28360/5 = 5672 from by decide, show 28360/6 = 4726 from by decide, show 28360/7 = 4051 from by decide, show 28360/8 = 3545 from by decide, show 28360/9 = 3151 from by decide, show 28360/10 = 2836 from by decide]
    exact comparison_28360
  · rw [show 8000+40*510 = 28400 from by decide]
    simp only [Row, show 28400+40 = 28440 from by decide, show 28400/2 = 14200 from by decide, show 28400/3 = 9466 from by decide, show 28400/4 = 7100 from by decide, show 28400/5 = 5680 from by decide, show 28400/6 = 4733 from by decide, show 28400/7 = 4057 from by decide, show 28400/8 = 3550 from by decide, show 28400/9 = 3155 from by decide, show 28400/10 = 2840 from by decide]
    exact comparison_28400
  · rw [show 8000+40*511 = 28440 from by decide]
    simp only [Row, show 28440+40 = 28480 from by decide, show 28440/2 = 14220 from by decide, show 28440/3 = 9480 from by decide, show 28440/4 = 7110 from by decide, show 28440/5 = 5688 from by decide, show 28440/6 = 4740 from by decide, show 28440/7 = 4062 from by decide, show 28440/8 = 3555 from by decide, show 28440/9 = 3160 from by decide, show 28440/10 = 2844 from by decide]
    exact comparison_28440
  · rw [show 8000+40*512 = 28480 from by decide]
    simp only [Row, show 28480+40 = 28520 from by decide, show 28480/2 = 14240 from by decide, show 28480/3 = 9493 from by decide, show 28480/4 = 7120 from by decide, show 28480/5 = 5696 from by decide, show 28480/6 = 4746 from by decide, show 28480/7 = 4068 from by decide, show 28480/8 = 3560 from by decide, show 28480/9 = 3164 from by decide, show 28480/10 = 2848 from by decide]
    exact comparison_28480
  · rw [show 8000+40*513 = 28520 from by decide]
    simp only [Row, show 28520+40 = 28560 from by decide, show 28520/2 = 14260 from by decide, show 28520/3 = 9506 from by decide, show 28520/4 = 7130 from by decide, show 28520/5 = 5704 from by decide, show 28520/6 = 4753 from by decide, show 28520/7 = 4074 from by decide, show 28520/8 = 3565 from by decide, show 28520/9 = 3168 from by decide, show 28520/10 = 2852 from by decide]
    exact comparison_28520
  · rw [show 8000+40*514 = 28560 from by decide]
    simp only [Row, show 28560+40 = 28600 from by decide, show 28560/2 = 14280 from by decide, show 28560/3 = 9520 from by decide, show 28560/4 = 7140 from by decide, show 28560/5 = 5712 from by decide, show 28560/6 = 4760 from by decide, show 28560/7 = 4080 from by decide, show 28560/8 = 3570 from by decide, show 28560/9 = 3173 from by decide, show 28560/10 = 2856 from by decide]
    exact comparison_28560
  · rw [show 8000+40*515 = 28600 from by decide]
    simp only [Row, show 28600+40 = 28640 from by decide, show 28600/2 = 14300 from by decide, show 28600/3 = 9533 from by decide, show 28600/4 = 7150 from by decide, show 28600/5 = 5720 from by decide, show 28600/6 = 4766 from by decide, show 28600/7 = 4085 from by decide, show 28600/8 = 3575 from by decide, show 28600/9 = 3177 from by decide, show 28600/10 = 2860 from by decide]
    exact comparison_28600
  · rw [show 8000+40*516 = 28640 from by decide]
    simp only [Row, show 28640+40 = 28680 from by decide, show 28640/2 = 14320 from by decide, show 28640/3 = 9546 from by decide, show 28640/4 = 7160 from by decide, show 28640/5 = 5728 from by decide, show 28640/6 = 4773 from by decide, show 28640/7 = 4091 from by decide, show 28640/8 = 3580 from by decide, show 28640/9 = 3182 from by decide, show 28640/10 = 2864 from by decide]
    exact comparison_28640
  · rw [show 8000+40*517 = 28680 from by decide]
    simp only [Row, show 28680+40 = 28720 from by decide, show 28680/2 = 14340 from by decide, show 28680/3 = 9560 from by decide, show 28680/4 = 7170 from by decide, show 28680/5 = 5736 from by decide, show 28680/6 = 4780 from by decide, show 28680/7 = 4097 from by decide, show 28680/8 = 3585 from by decide, show 28680/9 = 3186 from by decide, show 28680/10 = 2868 from by decide]
    exact comparison_28680
  · rw [show 8000+40*518 = 28720 from by decide]
    simp only [Row, show 28720+40 = 28760 from by decide, show 28720/2 = 14360 from by decide, show 28720/3 = 9573 from by decide, show 28720/4 = 7180 from by decide, show 28720/5 = 5744 from by decide, show 28720/6 = 4786 from by decide, show 28720/7 = 4102 from by decide, show 28720/8 = 3590 from by decide, show 28720/9 = 3191 from by decide, show 28720/10 = 2872 from by decide]
    exact comparison_28720
  · rw [show 8000+40*519 = 28760 from by decide]
    simp only [Row, show 28760+40 = 28800 from by decide, show 28760/2 = 14380 from by decide, show 28760/3 = 9586 from by decide, show 28760/4 = 7190 from by decide, show 28760/5 = 5752 from by decide, show 28760/6 = 4793 from by decide, show 28760/7 = 4108 from by decide, show 28760/8 = 3595 from by decide, show 28760/9 = 3195 from by decide, show 28760/10 = 2876 from by decide]
    exact comparison_28760
  · rw [show 8000+40*520 = 28800 from by decide]
    simp only [Row, show 28800+40 = 28840 from by decide, show 28800/2 = 14400 from by decide, show 28800/3 = 9600 from by decide, show 28800/4 = 7200 from by decide, show 28800/5 = 5760 from by decide, show 28800/6 = 4800 from by decide, show 28800/7 = 4114 from by decide, show 28800/8 = 3600 from by decide, show 28800/9 = 3200 from by decide, show 28800/10 = 2880 from by decide]
    exact comparison_28800
  · rw [show 8000+40*521 = 28840 from by decide]
    simp only [Row, show 28840+40 = 28880 from by decide, show 28840/2 = 14420 from by decide, show 28840/3 = 9613 from by decide, show 28840/4 = 7210 from by decide, show 28840/5 = 5768 from by decide, show 28840/6 = 4806 from by decide, show 28840/7 = 4120 from by decide, show 28840/8 = 3605 from by decide, show 28840/9 = 3204 from by decide, show 28840/10 = 2884 from by decide]
    exact comparison_28840
  · rw [show 8000+40*522 = 28880 from by decide]
    simp only [Row, show 28880+40 = 28920 from by decide, show 28880/2 = 14440 from by decide, show 28880/3 = 9626 from by decide, show 28880/4 = 7220 from by decide, show 28880/5 = 5776 from by decide, show 28880/6 = 4813 from by decide, show 28880/7 = 4125 from by decide, show 28880/8 = 3610 from by decide, show 28880/9 = 3208 from by decide, show 28880/10 = 2888 from by decide]
    exact comparison_28880
  · rw [show 8000+40*523 = 28920 from by decide]
    simp only [Row, show 28920+40 = 28960 from by decide, show 28920/2 = 14460 from by decide, show 28920/3 = 9640 from by decide, show 28920/4 = 7230 from by decide, show 28920/5 = 5784 from by decide, show 28920/6 = 4820 from by decide, show 28920/7 = 4131 from by decide, show 28920/8 = 3615 from by decide, show 28920/9 = 3213 from by decide, show 28920/10 = 2892 from by decide]
    exact comparison_28920
  · rw [show 8000+40*524 = 28960 from by decide]
    simp only [Row, show 28960+40 = 29000 from by decide, show 28960/2 = 14480 from by decide, show 28960/3 = 9653 from by decide, show 28960/4 = 7240 from by decide, show 28960/5 = 5792 from by decide, show 28960/6 = 4826 from by decide, show 28960/7 = 4137 from by decide, show 28960/8 = 3620 from by decide, show 28960/9 = 3217 from by decide, show 28960/10 = 2896 from by decide]
    exact comparison_28960
  · rw [show 8000+40*525 = 29000 from by decide]
    simp only [Row, show 29000+40 = 29040 from by decide, show 29000/2 = 14500 from by decide, show 29000/3 = 9666 from by decide, show 29000/4 = 7250 from by decide, show 29000/5 = 5800 from by decide, show 29000/6 = 4833 from by decide, show 29000/7 = 4142 from by decide, show 29000/8 = 3625 from by decide, show 29000/9 = 3222 from by decide, show 29000/10 = 2900 from by decide]
    exact comparison_29000
  · rw [show 8000+40*526 = 29040 from by decide]
    simp only [Row, show 29040+40 = 29080 from by decide, show 29040/2 = 14520 from by decide, show 29040/3 = 9680 from by decide, show 29040/4 = 7260 from by decide, show 29040/5 = 5808 from by decide, show 29040/6 = 4840 from by decide, show 29040/7 = 4148 from by decide, show 29040/8 = 3630 from by decide, show 29040/9 = 3226 from by decide, show 29040/10 = 2904 from by decide]
    exact comparison_29040
  · rw [show 8000+40*527 = 29080 from by decide]
    simp only [Row, show 29080+40 = 29120 from by decide, show 29080/2 = 14540 from by decide, show 29080/3 = 9693 from by decide, show 29080/4 = 7270 from by decide, show 29080/5 = 5816 from by decide, show 29080/6 = 4846 from by decide, show 29080/7 = 4154 from by decide, show 29080/8 = 3635 from by decide, show 29080/9 = 3231 from by decide, show 29080/10 = 2908 from by decide]
    exact comparison_29080
  · rw [show 8000+40*528 = 29120 from by decide]
    simp only [Row, show 29120+40 = 29160 from by decide, show 29120/2 = 14560 from by decide, show 29120/3 = 9706 from by decide, show 29120/4 = 7280 from by decide, show 29120/5 = 5824 from by decide, show 29120/6 = 4853 from by decide, show 29120/7 = 4160 from by decide, show 29120/8 = 3640 from by decide, show 29120/9 = 3235 from by decide, show 29120/10 = 2912 from by decide]
    exact comparison_29120
  · rw [show 8000+40*529 = 29160 from by decide]
    simp only [Row, show 29160+40 = 29200 from by decide, show 29160/2 = 14580 from by decide, show 29160/3 = 9720 from by decide, show 29160/4 = 7290 from by decide, show 29160/5 = 5832 from by decide, show 29160/6 = 4860 from by decide, show 29160/7 = 4165 from by decide, show 29160/8 = 3645 from by decide, show 29160/9 = 3240 from by decide, show 29160/10 = 2916 from by decide]
    exact comparison_29160
  · rw [show 8000+40*530 = 29200 from by decide]
    simp only [Row, show 29200+40 = 29240 from by decide, show 29200/2 = 14600 from by decide, show 29200/3 = 9733 from by decide, show 29200/4 = 7300 from by decide, show 29200/5 = 5840 from by decide, show 29200/6 = 4866 from by decide, show 29200/7 = 4171 from by decide, show 29200/8 = 3650 from by decide, show 29200/9 = 3244 from by decide, show 29200/10 = 2920 from by decide]
    exact comparison_29200
  · rw [show 8000+40*531 = 29240 from by decide]
    simp only [Row, show 29240+40 = 29280 from by decide, show 29240/2 = 14620 from by decide, show 29240/3 = 9746 from by decide, show 29240/4 = 7310 from by decide, show 29240/5 = 5848 from by decide, show 29240/6 = 4873 from by decide, show 29240/7 = 4177 from by decide, show 29240/8 = 3655 from by decide, show 29240/9 = 3248 from by decide, show 29240/10 = 2924 from by decide]
    exact comparison_29240
  · rw [show 8000+40*532 = 29280 from by decide]
    simp only [Row, show 29280+40 = 29320 from by decide, show 29280/2 = 14640 from by decide, show 29280/3 = 9760 from by decide, show 29280/4 = 7320 from by decide, show 29280/5 = 5856 from by decide, show 29280/6 = 4880 from by decide, show 29280/7 = 4182 from by decide, show 29280/8 = 3660 from by decide, show 29280/9 = 3253 from by decide, show 29280/10 = 2928 from by decide]
    exact comparison_29280
  · rw [show 8000+40*533 = 29320 from by decide]
    simp only [Row, show 29320+40 = 29360 from by decide, show 29320/2 = 14660 from by decide, show 29320/3 = 9773 from by decide, show 29320/4 = 7330 from by decide, show 29320/5 = 5864 from by decide, show 29320/6 = 4886 from by decide, show 29320/7 = 4188 from by decide, show 29320/8 = 3665 from by decide, show 29320/9 = 3257 from by decide, show 29320/10 = 2932 from by decide]
    exact comparison_29320
  · rw [show 8000+40*534 = 29360 from by decide]
    simp only [Row, show 29360+40 = 29400 from by decide, show 29360/2 = 14680 from by decide, show 29360/3 = 9786 from by decide, show 29360/4 = 7340 from by decide, show 29360/5 = 5872 from by decide, show 29360/6 = 4893 from by decide, show 29360/7 = 4194 from by decide, show 29360/8 = 3670 from by decide, show 29360/9 = 3262 from by decide, show 29360/10 = 2936 from by decide]
    exact comparison_29360
  · rw [show 8000+40*535 = 29400 from by decide]
    simp only [Row, show 29400+40 = 29440 from by decide, show 29400/2 = 14700 from by decide, show 29400/3 = 9800 from by decide, show 29400/4 = 7350 from by decide, show 29400/5 = 5880 from by decide, show 29400/6 = 4900 from by decide, show 29400/7 = 4200 from by decide, show 29400/8 = 3675 from by decide, show 29400/9 = 3266 from by decide, show 29400/10 = 2940 from by decide]
    exact comparison_29400
  · rw [show 8000+40*536 = 29440 from by decide]
    simp only [Row, show 29440+40 = 29480 from by decide, show 29440/2 = 14720 from by decide, show 29440/3 = 9813 from by decide, show 29440/4 = 7360 from by decide, show 29440/5 = 5888 from by decide, show 29440/6 = 4906 from by decide, show 29440/7 = 4205 from by decide, show 29440/8 = 3680 from by decide, show 29440/9 = 3271 from by decide, show 29440/10 = 2944 from by decide]
    exact comparison_29440
  · rw [show 8000+40*537 = 29480 from by decide]
    simp only [Row, show 29480+40 = 29520 from by decide, show 29480/2 = 14740 from by decide, show 29480/3 = 9826 from by decide, show 29480/4 = 7370 from by decide, show 29480/5 = 5896 from by decide, show 29480/6 = 4913 from by decide, show 29480/7 = 4211 from by decide, show 29480/8 = 3685 from by decide, show 29480/9 = 3275 from by decide, show 29480/10 = 2948 from by decide]
    exact comparison_29480
  · rw [show 8000+40*538 = 29520 from by decide]
    simp only [Row, show 29520+40 = 29560 from by decide, show 29520/2 = 14760 from by decide, show 29520/3 = 9840 from by decide, show 29520/4 = 7380 from by decide, show 29520/5 = 5904 from by decide, show 29520/6 = 4920 from by decide, show 29520/7 = 4217 from by decide, show 29520/8 = 3690 from by decide, show 29520/9 = 3280 from by decide, show 29520/10 = 2952 from by decide]
    exact comparison_29520
  · rw [show 8000+40*539 = 29560 from by decide]
    simp only [Row, show 29560+40 = 29600 from by decide, show 29560/2 = 14780 from by decide, show 29560/3 = 9853 from by decide, show 29560/4 = 7390 from by decide, show 29560/5 = 5912 from by decide, show 29560/6 = 4926 from by decide, show 29560/7 = 4222 from by decide, show 29560/8 = 3695 from by decide, show 29560/9 = 3284 from by decide, show 29560/10 = 2956 from by decide]
    exact comparison_29560
  · rw [show 8000+40*540 = 29600 from by decide]
    simp only [Row, show 29600+40 = 29640 from by decide, show 29600/2 = 14800 from by decide, show 29600/3 = 9866 from by decide, show 29600/4 = 7400 from by decide, show 29600/5 = 5920 from by decide, show 29600/6 = 4933 from by decide, show 29600/7 = 4228 from by decide, show 29600/8 = 3700 from by decide, show 29600/9 = 3288 from by decide, show 29600/10 = 2960 from by decide]
    exact comparison_29600
  · rw [show 8000+40*541 = 29640 from by decide]
    simp only [Row, show 29640+40 = 29680 from by decide, show 29640/2 = 14820 from by decide, show 29640/3 = 9880 from by decide, show 29640/4 = 7410 from by decide, show 29640/5 = 5928 from by decide, show 29640/6 = 4940 from by decide, show 29640/7 = 4234 from by decide, show 29640/8 = 3705 from by decide, show 29640/9 = 3293 from by decide, show 29640/10 = 2964 from by decide]
    exact comparison_29640
  · rw [show 8000+40*542 = 29680 from by decide]
    simp only [Row, show 29680+40 = 29720 from by decide, show 29680/2 = 14840 from by decide, show 29680/3 = 9893 from by decide, show 29680/4 = 7420 from by decide, show 29680/5 = 5936 from by decide, show 29680/6 = 4946 from by decide, show 29680/7 = 4240 from by decide, show 29680/8 = 3710 from by decide, show 29680/9 = 3297 from by decide, show 29680/10 = 2968 from by decide]
    exact comparison_29680
  · rw [show 8000+40*543 = 29720 from by decide]
    simp only [Row, show 29720+40 = 29760 from by decide, show 29720/2 = 14860 from by decide, show 29720/3 = 9906 from by decide, show 29720/4 = 7430 from by decide, show 29720/5 = 5944 from by decide, show 29720/6 = 4953 from by decide, show 29720/7 = 4245 from by decide, show 29720/8 = 3715 from by decide, show 29720/9 = 3302 from by decide, show 29720/10 = 2972 from by decide]
    exact comparison_29720
  · rw [show 8000+40*544 = 29760 from by decide]
    simp only [Row, show 29760+40 = 29800 from by decide, show 29760/2 = 14880 from by decide, show 29760/3 = 9920 from by decide, show 29760/4 = 7440 from by decide, show 29760/5 = 5952 from by decide, show 29760/6 = 4960 from by decide, show 29760/7 = 4251 from by decide, show 29760/8 = 3720 from by decide, show 29760/9 = 3306 from by decide, show 29760/10 = 2976 from by decide]
    exact comparison_29760
  · rw [show 8000+40*545 = 29800 from by decide]
    simp only [Row, show 29800+40 = 29840 from by decide, show 29800/2 = 14900 from by decide, show 29800/3 = 9933 from by decide, show 29800/4 = 7450 from by decide, show 29800/5 = 5960 from by decide, show 29800/6 = 4966 from by decide, show 29800/7 = 4257 from by decide, show 29800/8 = 3725 from by decide, show 29800/9 = 3311 from by decide, show 29800/10 = 2980 from by decide]
    exact comparison_29800
  · rw [show 8000+40*546 = 29840 from by decide]
    simp only [Row, show 29840+40 = 29880 from by decide, show 29840/2 = 14920 from by decide, show 29840/3 = 9946 from by decide, show 29840/4 = 7460 from by decide, show 29840/5 = 5968 from by decide, show 29840/6 = 4973 from by decide, show 29840/7 = 4262 from by decide, show 29840/8 = 3730 from by decide, show 29840/9 = 3315 from by decide, show 29840/10 = 2984 from by decide]
    exact comparison_29840
  · rw [show 8000+40*547 = 29880 from by decide]
    simp only [Row, show 29880+40 = 29920 from by decide, show 29880/2 = 14940 from by decide, show 29880/3 = 9960 from by decide, show 29880/4 = 7470 from by decide, show 29880/5 = 5976 from by decide, show 29880/6 = 4980 from by decide, show 29880/7 = 4268 from by decide, show 29880/8 = 3735 from by decide, show 29880/9 = 3320 from by decide, show 29880/10 = 2988 from by decide]
    exact comparison_29880
  · rw [show 8000+40*548 = 29920 from by decide]
    simp only [Row, show 29920+40 = 29960 from by decide, show 29920/2 = 14960 from by decide, show 29920/3 = 9973 from by decide, show 29920/4 = 7480 from by decide, show 29920/5 = 5984 from by decide, show 29920/6 = 4986 from by decide, show 29920/7 = 4274 from by decide, show 29920/8 = 3740 from by decide, show 29920/9 = 3324 from by decide, show 29920/10 = 2992 from by decide]
    exact comparison_29920
  · rw [show 8000+40*549 = 29960 from by decide]
    simp only [Row, show 29960+40 = 30000 from by decide, show 29960/2 = 14980 from by decide, show 29960/3 = 9986 from by decide, show 29960/4 = 7490 from by decide, show 29960/5 = 5992 from by decide, show 29960/6 = 4993 from by decide, show 29960/7 = 4280 from by decide, show 29960/8 = 3745 from by decide, show 29960/9 = 3328 from by decide, show 29960/10 = 2996 from by decide]
    exact comparison_29960

private theorem rowGroup_550 (k : ℕ) (h1 : 550 ≤ k) (h2 : k < 600) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*550 = 30000 from by decide]
    simp only [Row, show 30000+40 = 30040 from by decide, show 30000/2 = 15000 from by decide, show 30000/3 = 10000 from by decide, show 30000/4 = 7500 from by decide, show 30000/5 = 6000 from by decide, show 30000/6 = 5000 from by decide, show 30000/7 = 4285 from by decide, show 30000/8 = 3750 from by decide, show 30000/9 = 3333 from by decide, show 30000/10 = 3000 from by decide]
    exact comparison_30000
  · rw [show 8000+40*551 = 30040 from by decide]
    simp only [Row, show 30040+40 = 30080 from by decide, show 30040/2 = 15020 from by decide, show 30040/3 = 10013 from by decide, show 30040/4 = 7510 from by decide, show 30040/5 = 6008 from by decide, show 30040/6 = 5006 from by decide, show 30040/7 = 4291 from by decide, show 30040/8 = 3755 from by decide, show 30040/9 = 3337 from by decide, show 30040/10 = 3004 from by decide]
    exact comparison_30040
  · rw [show 8000+40*552 = 30080 from by decide]
    simp only [Row, show 30080+40 = 30120 from by decide, show 30080/2 = 15040 from by decide, show 30080/3 = 10026 from by decide, show 30080/4 = 7520 from by decide, show 30080/5 = 6016 from by decide, show 30080/6 = 5013 from by decide, show 30080/7 = 4297 from by decide, show 30080/8 = 3760 from by decide, show 30080/9 = 3342 from by decide, show 30080/10 = 3008 from by decide]
    exact comparison_30080
  · rw [show 8000+40*553 = 30120 from by decide]
    simp only [Row, show 30120+40 = 30160 from by decide, show 30120/2 = 15060 from by decide, show 30120/3 = 10040 from by decide, show 30120/4 = 7530 from by decide, show 30120/5 = 6024 from by decide, show 30120/6 = 5020 from by decide, show 30120/7 = 4302 from by decide, show 30120/8 = 3765 from by decide, show 30120/9 = 3346 from by decide, show 30120/10 = 3012 from by decide]
    exact comparison_30120
  · rw [show 8000+40*554 = 30160 from by decide]
    simp only [Row, show 30160+40 = 30200 from by decide, show 30160/2 = 15080 from by decide, show 30160/3 = 10053 from by decide, show 30160/4 = 7540 from by decide, show 30160/5 = 6032 from by decide, show 30160/6 = 5026 from by decide, show 30160/7 = 4308 from by decide, show 30160/8 = 3770 from by decide, show 30160/9 = 3351 from by decide, show 30160/10 = 3016 from by decide]
    exact comparison_30160
  · rw [show 8000+40*555 = 30200 from by decide]
    simp only [Row, show 30200+40 = 30240 from by decide, show 30200/2 = 15100 from by decide, show 30200/3 = 10066 from by decide, show 30200/4 = 7550 from by decide, show 30200/5 = 6040 from by decide, show 30200/6 = 5033 from by decide, show 30200/7 = 4314 from by decide, show 30200/8 = 3775 from by decide, show 30200/9 = 3355 from by decide, show 30200/10 = 3020 from by decide]
    exact comparison_30200
  · rw [show 8000+40*556 = 30240 from by decide]
    simp only [Row, show 30240+40 = 30280 from by decide, show 30240/2 = 15120 from by decide, show 30240/3 = 10080 from by decide, show 30240/4 = 7560 from by decide, show 30240/5 = 6048 from by decide, show 30240/6 = 5040 from by decide, show 30240/7 = 4320 from by decide, show 30240/8 = 3780 from by decide, show 30240/9 = 3360 from by decide, show 30240/10 = 3024 from by decide]
    exact comparison_30240
  · rw [show 8000+40*557 = 30280 from by decide]
    simp only [Row, show 30280+40 = 30320 from by decide, show 30280/2 = 15140 from by decide, show 30280/3 = 10093 from by decide, show 30280/4 = 7570 from by decide, show 30280/5 = 6056 from by decide, show 30280/6 = 5046 from by decide, show 30280/7 = 4325 from by decide, show 30280/8 = 3785 from by decide, show 30280/9 = 3364 from by decide, show 30280/10 = 3028 from by decide]
    exact comparison_30280
  · rw [show 8000+40*558 = 30320 from by decide]
    simp only [Row, show 30320+40 = 30360 from by decide, show 30320/2 = 15160 from by decide, show 30320/3 = 10106 from by decide, show 30320/4 = 7580 from by decide, show 30320/5 = 6064 from by decide, show 30320/6 = 5053 from by decide, show 30320/7 = 4331 from by decide, show 30320/8 = 3790 from by decide, show 30320/9 = 3368 from by decide, show 30320/10 = 3032 from by decide]
    exact comparison_30320
  · rw [show 8000+40*559 = 30360 from by decide]
    simp only [Row, show 30360+40 = 30400 from by decide, show 30360/2 = 15180 from by decide, show 30360/3 = 10120 from by decide, show 30360/4 = 7590 from by decide, show 30360/5 = 6072 from by decide, show 30360/6 = 5060 from by decide, show 30360/7 = 4337 from by decide, show 30360/8 = 3795 from by decide, show 30360/9 = 3373 from by decide, show 30360/10 = 3036 from by decide]
    exact comparison_30360
  · rw [show 8000+40*560 = 30400 from by decide]
    simp only [Row, show 30400+40 = 30440 from by decide, show 30400/2 = 15200 from by decide, show 30400/3 = 10133 from by decide, show 30400/4 = 7600 from by decide, show 30400/5 = 6080 from by decide, show 30400/6 = 5066 from by decide, show 30400/7 = 4342 from by decide, show 30400/8 = 3800 from by decide, show 30400/9 = 3377 from by decide, show 30400/10 = 3040 from by decide]
    exact comparison_30400
  · rw [show 8000+40*561 = 30440 from by decide]
    simp only [Row, show 30440+40 = 30480 from by decide, show 30440/2 = 15220 from by decide, show 30440/3 = 10146 from by decide, show 30440/4 = 7610 from by decide, show 30440/5 = 6088 from by decide, show 30440/6 = 5073 from by decide, show 30440/7 = 4348 from by decide, show 30440/8 = 3805 from by decide, show 30440/9 = 3382 from by decide, show 30440/10 = 3044 from by decide]
    exact comparison_30440
  · rw [show 8000+40*562 = 30480 from by decide]
    simp only [Row, show 30480+40 = 30520 from by decide, show 30480/2 = 15240 from by decide, show 30480/3 = 10160 from by decide, show 30480/4 = 7620 from by decide, show 30480/5 = 6096 from by decide, show 30480/6 = 5080 from by decide, show 30480/7 = 4354 from by decide, show 30480/8 = 3810 from by decide, show 30480/9 = 3386 from by decide, show 30480/10 = 3048 from by decide]
    exact comparison_30480
  · rw [show 8000+40*563 = 30520 from by decide]
    simp only [Row, show 30520+40 = 30560 from by decide, show 30520/2 = 15260 from by decide, show 30520/3 = 10173 from by decide, show 30520/4 = 7630 from by decide, show 30520/5 = 6104 from by decide, show 30520/6 = 5086 from by decide, show 30520/7 = 4360 from by decide, show 30520/8 = 3815 from by decide, show 30520/9 = 3391 from by decide, show 30520/10 = 3052 from by decide]
    exact comparison_30520
  · rw [show 8000+40*564 = 30560 from by decide]
    simp only [Row, show 30560+40 = 30600 from by decide, show 30560/2 = 15280 from by decide, show 30560/3 = 10186 from by decide, show 30560/4 = 7640 from by decide, show 30560/5 = 6112 from by decide, show 30560/6 = 5093 from by decide, show 30560/7 = 4365 from by decide, show 30560/8 = 3820 from by decide, show 30560/9 = 3395 from by decide, show 30560/10 = 3056 from by decide]
    exact comparison_30560
  · rw [show 8000+40*565 = 30600 from by decide]
    simp only [Row, show 30600+40 = 30640 from by decide, show 30600/2 = 15300 from by decide, show 30600/3 = 10200 from by decide, show 30600/4 = 7650 from by decide, show 30600/5 = 6120 from by decide, show 30600/6 = 5100 from by decide, show 30600/7 = 4371 from by decide, show 30600/8 = 3825 from by decide, show 30600/9 = 3400 from by decide, show 30600/10 = 3060 from by decide]
    exact comparison_30600
  · rw [show 8000+40*566 = 30640 from by decide]
    simp only [Row, show 30640+40 = 30680 from by decide, show 30640/2 = 15320 from by decide, show 30640/3 = 10213 from by decide, show 30640/4 = 7660 from by decide, show 30640/5 = 6128 from by decide, show 30640/6 = 5106 from by decide, show 30640/7 = 4377 from by decide, show 30640/8 = 3830 from by decide, show 30640/9 = 3404 from by decide, show 30640/10 = 3064 from by decide]
    exact comparison_30640
  · rw [show 8000+40*567 = 30680 from by decide]
    simp only [Row, show 30680+40 = 30720 from by decide, show 30680/2 = 15340 from by decide, show 30680/3 = 10226 from by decide, show 30680/4 = 7670 from by decide, show 30680/5 = 6136 from by decide, show 30680/6 = 5113 from by decide, show 30680/7 = 4382 from by decide, show 30680/8 = 3835 from by decide, show 30680/9 = 3408 from by decide, show 30680/10 = 3068 from by decide]
    exact comparison_30680
  · rw [show 8000+40*568 = 30720 from by decide]
    simp only [Row, show 30720+40 = 30760 from by decide, show 30720/2 = 15360 from by decide, show 30720/3 = 10240 from by decide, show 30720/4 = 7680 from by decide, show 30720/5 = 6144 from by decide, show 30720/6 = 5120 from by decide, show 30720/7 = 4388 from by decide, show 30720/8 = 3840 from by decide, show 30720/9 = 3413 from by decide, show 30720/10 = 3072 from by decide]
    exact comparison_30720
  · rw [show 8000+40*569 = 30760 from by decide]
    simp only [Row, show 30760+40 = 30800 from by decide, show 30760/2 = 15380 from by decide, show 30760/3 = 10253 from by decide, show 30760/4 = 7690 from by decide, show 30760/5 = 6152 from by decide, show 30760/6 = 5126 from by decide, show 30760/7 = 4394 from by decide, show 30760/8 = 3845 from by decide, show 30760/9 = 3417 from by decide, show 30760/10 = 3076 from by decide]
    exact comparison_30760
  · rw [show 8000+40*570 = 30800 from by decide]
    simp only [Row, show 30800+40 = 30840 from by decide, show 30800/2 = 15400 from by decide, show 30800/3 = 10266 from by decide, show 30800/4 = 7700 from by decide, show 30800/5 = 6160 from by decide, show 30800/6 = 5133 from by decide, show 30800/7 = 4400 from by decide, show 30800/8 = 3850 from by decide, show 30800/9 = 3422 from by decide, show 30800/10 = 3080 from by decide]
    exact comparison_30800
  · rw [show 8000+40*571 = 30840 from by decide]
    simp only [Row, show 30840+40 = 30880 from by decide, show 30840/2 = 15420 from by decide, show 30840/3 = 10280 from by decide, show 30840/4 = 7710 from by decide, show 30840/5 = 6168 from by decide, show 30840/6 = 5140 from by decide, show 30840/7 = 4405 from by decide, show 30840/8 = 3855 from by decide, show 30840/9 = 3426 from by decide, show 30840/10 = 3084 from by decide]
    exact comparison_30840
  · rw [show 8000+40*572 = 30880 from by decide]
    simp only [Row, show 30880+40 = 30920 from by decide, show 30880/2 = 15440 from by decide, show 30880/3 = 10293 from by decide, show 30880/4 = 7720 from by decide, show 30880/5 = 6176 from by decide, show 30880/6 = 5146 from by decide, show 30880/7 = 4411 from by decide, show 30880/8 = 3860 from by decide, show 30880/9 = 3431 from by decide, show 30880/10 = 3088 from by decide]
    exact comparison_30880
  · rw [show 8000+40*573 = 30920 from by decide]
    simp only [Row, show 30920+40 = 30960 from by decide, show 30920/2 = 15460 from by decide, show 30920/3 = 10306 from by decide, show 30920/4 = 7730 from by decide, show 30920/5 = 6184 from by decide, show 30920/6 = 5153 from by decide, show 30920/7 = 4417 from by decide, show 30920/8 = 3865 from by decide, show 30920/9 = 3435 from by decide, show 30920/10 = 3092 from by decide]
    exact comparison_30920
  · rw [show 8000+40*574 = 30960 from by decide]
    simp only [Row, show 30960+40 = 31000 from by decide, show 30960/2 = 15480 from by decide, show 30960/3 = 10320 from by decide, show 30960/4 = 7740 from by decide, show 30960/5 = 6192 from by decide, show 30960/6 = 5160 from by decide, show 30960/7 = 4422 from by decide, show 30960/8 = 3870 from by decide, show 30960/9 = 3440 from by decide, show 30960/10 = 3096 from by decide]
    exact comparison_30960
  · rw [show 8000+40*575 = 31000 from by decide]
    simp only [Row, show 31000+40 = 31040 from by decide, show 31000/2 = 15500 from by decide, show 31000/3 = 10333 from by decide, show 31000/4 = 7750 from by decide, show 31000/5 = 6200 from by decide, show 31000/6 = 5166 from by decide, show 31000/7 = 4428 from by decide, show 31000/8 = 3875 from by decide, show 31000/9 = 3444 from by decide, show 31000/10 = 3100 from by decide]
    exact comparison_31000
  · rw [show 8000+40*576 = 31040 from by decide]
    simp only [Row, show 31040+40 = 31080 from by decide, show 31040/2 = 15520 from by decide, show 31040/3 = 10346 from by decide, show 31040/4 = 7760 from by decide, show 31040/5 = 6208 from by decide, show 31040/6 = 5173 from by decide, show 31040/7 = 4434 from by decide, show 31040/8 = 3880 from by decide, show 31040/9 = 3448 from by decide, show 31040/10 = 3104 from by decide]
    exact comparison_31040
  · rw [show 8000+40*577 = 31080 from by decide]
    simp only [Row, show 31080+40 = 31120 from by decide, show 31080/2 = 15540 from by decide, show 31080/3 = 10360 from by decide, show 31080/4 = 7770 from by decide, show 31080/5 = 6216 from by decide, show 31080/6 = 5180 from by decide, show 31080/7 = 4440 from by decide, show 31080/8 = 3885 from by decide, show 31080/9 = 3453 from by decide, show 31080/10 = 3108 from by decide]
    exact comparison_31080
  · rw [show 8000+40*578 = 31120 from by decide]
    simp only [Row, show 31120+40 = 31160 from by decide, show 31120/2 = 15560 from by decide, show 31120/3 = 10373 from by decide, show 31120/4 = 7780 from by decide, show 31120/5 = 6224 from by decide, show 31120/6 = 5186 from by decide, show 31120/7 = 4445 from by decide, show 31120/8 = 3890 from by decide, show 31120/9 = 3457 from by decide, show 31120/10 = 3112 from by decide]
    exact comparison_31120
  · rw [show 8000+40*579 = 31160 from by decide]
    simp only [Row, show 31160+40 = 31200 from by decide, show 31160/2 = 15580 from by decide, show 31160/3 = 10386 from by decide, show 31160/4 = 7790 from by decide, show 31160/5 = 6232 from by decide, show 31160/6 = 5193 from by decide, show 31160/7 = 4451 from by decide, show 31160/8 = 3895 from by decide, show 31160/9 = 3462 from by decide, show 31160/10 = 3116 from by decide]
    exact comparison_31160
  · rw [show 8000+40*580 = 31200 from by decide]
    simp only [Row, show 31200+40 = 31240 from by decide, show 31200/2 = 15600 from by decide, show 31200/3 = 10400 from by decide, show 31200/4 = 7800 from by decide, show 31200/5 = 6240 from by decide, show 31200/6 = 5200 from by decide, show 31200/7 = 4457 from by decide, show 31200/8 = 3900 from by decide, show 31200/9 = 3466 from by decide, show 31200/10 = 3120 from by decide]
    exact comparison_31200
  · rw [show 8000+40*581 = 31240 from by decide]
    simp only [Row, show 31240+40 = 31280 from by decide, show 31240/2 = 15620 from by decide, show 31240/3 = 10413 from by decide, show 31240/4 = 7810 from by decide, show 31240/5 = 6248 from by decide, show 31240/6 = 5206 from by decide, show 31240/7 = 4462 from by decide, show 31240/8 = 3905 from by decide, show 31240/9 = 3471 from by decide, show 31240/10 = 3124 from by decide]
    exact comparison_31240
  · rw [show 8000+40*582 = 31280 from by decide]
    simp only [Row, show 31280+40 = 31320 from by decide, show 31280/2 = 15640 from by decide, show 31280/3 = 10426 from by decide, show 31280/4 = 7820 from by decide, show 31280/5 = 6256 from by decide, show 31280/6 = 5213 from by decide, show 31280/7 = 4468 from by decide, show 31280/8 = 3910 from by decide, show 31280/9 = 3475 from by decide, show 31280/10 = 3128 from by decide]
    exact comparison_31280
  · rw [show 8000+40*583 = 31320 from by decide]
    simp only [Row, show 31320+40 = 31360 from by decide, show 31320/2 = 15660 from by decide, show 31320/3 = 10440 from by decide, show 31320/4 = 7830 from by decide, show 31320/5 = 6264 from by decide, show 31320/6 = 5220 from by decide, show 31320/7 = 4474 from by decide, show 31320/8 = 3915 from by decide, show 31320/9 = 3480 from by decide, show 31320/10 = 3132 from by decide]
    exact comparison_31320
  · rw [show 8000+40*584 = 31360 from by decide]
    simp only [Row, show 31360+40 = 31400 from by decide, show 31360/2 = 15680 from by decide, show 31360/3 = 10453 from by decide, show 31360/4 = 7840 from by decide, show 31360/5 = 6272 from by decide, show 31360/6 = 5226 from by decide, show 31360/7 = 4480 from by decide, show 31360/8 = 3920 from by decide, show 31360/9 = 3484 from by decide, show 31360/10 = 3136 from by decide]
    exact comparison_31360
  · rw [show 8000+40*585 = 31400 from by decide]
    simp only [Row, show 31400+40 = 31440 from by decide, show 31400/2 = 15700 from by decide, show 31400/3 = 10466 from by decide, show 31400/4 = 7850 from by decide, show 31400/5 = 6280 from by decide, show 31400/6 = 5233 from by decide, show 31400/7 = 4485 from by decide, show 31400/8 = 3925 from by decide, show 31400/9 = 3488 from by decide, show 31400/10 = 3140 from by decide]
    exact comparison_31400
  · rw [show 8000+40*586 = 31440 from by decide]
    simp only [Row, show 31440+40 = 31480 from by decide, show 31440/2 = 15720 from by decide, show 31440/3 = 10480 from by decide, show 31440/4 = 7860 from by decide, show 31440/5 = 6288 from by decide, show 31440/6 = 5240 from by decide, show 31440/7 = 4491 from by decide, show 31440/8 = 3930 from by decide, show 31440/9 = 3493 from by decide, show 31440/10 = 3144 from by decide]
    exact comparison_31440
  · rw [show 8000+40*587 = 31480 from by decide]
    simp only [Row, show 31480+40 = 31520 from by decide, show 31480/2 = 15740 from by decide, show 31480/3 = 10493 from by decide, show 31480/4 = 7870 from by decide, show 31480/5 = 6296 from by decide, show 31480/6 = 5246 from by decide, show 31480/7 = 4497 from by decide, show 31480/8 = 3935 from by decide, show 31480/9 = 3497 from by decide, show 31480/10 = 3148 from by decide]
    exact comparison_31480
  · rw [show 8000+40*588 = 31520 from by decide]
    simp only [Row, show 31520+40 = 31560 from by decide, show 31520/2 = 15760 from by decide, show 31520/3 = 10506 from by decide, show 31520/4 = 7880 from by decide, show 31520/5 = 6304 from by decide, show 31520/6 = 5253 from by decide, show 31520/7 = 4502 from by decide, show 31520/8 = 3940 from by decide, show 31520/9 = 3502 from by decide, show 31520/10 = 3152 from by decide]
    exact comparison_31520
  · rw [show 8000+40*589 = 31560 from by decide]
    simp only [Row, show 31560+40 = 31600 from by decide, show 31560/2 = 15780 from by decide, show 31560/3 = 10520 from by decide, show 31560/4 = 7890 from by decide, show 31560/5 = 6312 from by decide, show 31560/6 = 5260 from by decide, show 31560/7 = 4508 from by decide, show 31560/8 = 3945 from by decide, show 31560/9 = 3506 from by decide, show 31560/10 = 3156 from by decide]
    exact comparison_31560
  · rw [show 8000+40*590 = 31600 from by decide]
    simp only [Row, show 31600+40 = 31640 from by decide, show 31600/2 = 15800 from by decide, show 31600/3 = 10533 from by decide, show 31600/4 = 7900 from by decide, show 31600/5 = 6320 from by decide, show 31600/6 = 5266 from by decide, show 31600/7 = 4514 from by decide, show 31600/8 = 3950 from by decide, show 31600/9 = 3511 from by decide, show 31600/10 = 3160 from by decide]
    exact comparison_31600
  · rw [show 8000+40*591 = 31640 from by decide]
    simp only [Row, show 31640+40 = 31680 from by decide, show 31640/2 = 15820 from by decide, show 31640/3 = 10546 from by decide, show 31640/4 = 7910 from by decide, show 31640/5 = 6328 from by decide, show 31640/6 = 5273 from by decide, show 31640/7 = 4520 from by decide, show 31640/8 = 3955 from by decide, show 31640/9 = 3515 from by decide, show 31640/10 = 3164 from by decide]
    exact comparison_31640
  · rw [show 8000+40*592 = 31680 from by decide]
    simp only [Row, show 31680+40 = 31720 from by decide, show 31680/2 = 15840 from by decide, show 31680/3 = 10560 from by decide, show 31680/4 = 7920 from by decide, show 31680/5 = 6336 from by decide, show 31680/6 = 5280 from by decide, show 31680/7 = 4525 from by decide, show 31680/8 = 3960 from by decide, show 31680/9 = 3520 from by decide, show 31680/10 = 3168 from by decide]
    exact comparison_31680
  · rw [show 8000+40*593 = 31720 from by decide]
    simp only [Row, show 31720+40 = 31760 from by decide, show 31720/2 = 15860 from by decide, show 31720/3 = 10573 from by decide, show 31720/4 = 7930 from by decide, show 31720/5 = 6344 from by decide, show 31720/6 = 5286 from by decide, show 31720/7 = 4531 from by decide, show 31720/8 = 3965 from by decide, show 31720/9 = 3524 from by decide, show 31720/10 = 3172 from by decide]
    exact comparison_31720
  · rw [show 8000+40*594 = 31760 from by decide]
    simp only [Row, show 31760+40 = 31800 from by decide, show 31760/2 = 15880 from by decide, show 31760/3 = 10586 from by decide, show 31760/4 = 7940 from by decide, show 31760/5 = 6352 from by decide, show 31760/6 = 5293 from by decide, show 31760/7 = 4537 from by decide, show 31760/8 = 3970 from by decide, show 31760/9 = 3528 from by decide, show 31760/10 = 3176 from by decide]
    exact comparison_31760
  · rw [show 8000+40*595 = 31800 from by decide]
    simp only [Row, show 31800+40 = 31840 from by decide, show 31800/2 = 15900 from by decide, show 31800/3 = 10600 from by decide, show 31800/4 = 7950 from by decide, show 31800/5 = 6360 from by decide, show 31800/6 = 5300 from by decide, show 31800/7 = 4542 from by decide, show 31800/8 = 3975 from by decide, show 31800/9 = 3533 from by decide, show 31800/10 = 3180 from by decide]
    exact comparison_31800
  · rw [show 8000+40*596 = 31840 from by decide]
    simp only [Row, show 31840+40 = 31880 from by decide, show 31840/2 = 15920 from by decide, show 31840/3 = 10613 from by decide, show 31840/4 = 7960 from by decide, show 31840/5 = 6368 from by decide, show 31840/6 = 5306 from by decide, show 31840/7 = 4548 from by decide, show 31840/8 = 3980 from by decide, show 31840/9 = 3537 from by decide, show 31840/10 = 3184 from by decide]
    exact comparison_31840
  · rw [show 8000+40*597 = 31880 from by decide]
    simp only [Row, show 31880+40 = 31920 from by decide, show 31880/2 = 15940 from by decide, show 31880/3 = 10626 from by decide, show 31880/4 = 7970 from by decide, show 31880/5 = 6376 from by decide, show 31880/6 = 5313 from by decide, show 31880/7 = 4554 from by decide, show 31880/8 = 3985 from by decide, show 31880/9 = 3542 from by decide, show 31880/10 = 3188 from by decide]
    exact comparison_31880
  · rw [show 8000+40*598 = 31920 from by decide]
    simp only [Row, show 31920+40 = 31960 from by decide, show 31920/2 = 15960 from by decide, show 31920/3 = 10640 from by decide, show 31920/4 = 7980 from by decide, show 31920/5 = 6384 from by decide, show 31920/6 = 5320 from by decide, show 31920/7 = 4560 from by decide, show 31920/8 = 3990 from by decide, show 31920/9 = 3546 from by decide, show 31920/10 = 3192 from by decide]
    exact comparison_31920
  · rw [show 8000+40*599 = 31960 from by decide]
    simp only [Row, show 31960+40 = 32000 from by decide, show 31960/2 = 15980 from by decide, show 31960/3 = 10653 from by decide, show 31960/4 = 7990 from by decide, show 31960/5 = 6392 from by decide, show 31960/6 = 5326 from by decide, show 31960/7 = 4565 from by decide, show 31960/8 = 3995 from by decide, show 31960/9 = 3551 from by decide, show 31960/10 = 3196 from by decide]
    exact comparison_31960

private theorem rowGroup_600 (k : ℕ) (h1 : 600 ≤ k) (h2 : k < 650) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*600 = 32000 from by decide]
    simp only [Row, show 32000+40 = 32040 from by decide, show 32000/2 = 16000 from by decide, show 32000/3 = 10666 from by decide, show 32000/4 = 8000 from by decide, show 32000/5 = 6400 from by decide, show 32000/6 = 5333 from by decide, show 32000/7 = 4571 from by decide, show 32000/8 = 4000 from by decide, show 32000/9 = 3555 from by decide, show 32000/10 = 3200 from by decide]
    exact comparison_32000
  · rw [show 8000+40*601 = 32040 from by decide]
    simp only [Row, show 32040+40 = 32080 from by decide, show 32040/2 = 16020 from by decide, show 32040/3 = 10680 from by decide, show 32040/4 = 8010 from by decide, show 32040/5 = 6408 from by decide, show 32040/6 = 5340 from by decide, show 32040/7 = 4577 from by decide, show 32040/8 = 4005 from by decide, show 32040/9 = 3560 from by decide, show 32040/10 = 3204 from by decide]
    exact comparison_32040
  · rw [show 8000+40*602 = 32080 from by decide]
    simp only [Row, show 32080+40 = 32120 from by decide, show 32080/2 = 16040 from by decide, show 32080/3 = 10693 from by decide, show 32080/4 = 8020 from by decide, show 32080/5 = 6416 from by decide, show 32080/6 = 5346 from by decide, show 32080/7 = 4582 from by decide, show 32080/8 = 4010 from by decide, show 32080/9 = 3564 from by decide, show 32080/10 = 3208 from by decide]
    exact comparison_32080
  · rw [show 8000+40*603 = 32120 from by decide]
    simp only [Row, show 32120+40 = 32160 from by decide, show 32120/2 = 16060 from by decide, show 32120/3 = 10706 from by decide, show 32120/4 = 8030 from by decide, show 32120/5 = 6424 from by decide, show 32120/6 = 5353 from by decide, show 32120/7 = 4588 from by decide, show 32120/8 = 4015 from by decide, show 32120/9 = 3568 from by decide, show 32120/10 = 3212 from by decide]
    exact comparison_32120
  · rw [show 8000+40*604 = 32160 from by decide]
    simp only [Row, show 32160+40 = 32200 from by decide, show 32160/2 = 16080 from by decide, show 32160/3 = 10720 from by decide, show 32160/4 = 8040 from by decide, show 32160/5 = 6432 from by decide, show 32160/6 = 5360 from by decide, show 32160/7 = 4594 from by decide, show 32160/8 = 4020 from by decide, show 32160/9 = 3573 from by decide, show 32160/10 = 3216 from by decide]
    exact comparison_32160
  · rw [show 8000+40*605 = 32200 from by decide]
    simp only [Row, show 32200+40 = 32240 from by decide, show 32200/2 = 16100 from by decide, show 32200/3 = 10733 from by decide, show 32200/4 = 8050 from by decide, show 32200/5 = 6440 from by decide, show 32200/6 = 5366 from by decide, show 32200/7 = 4600 from by decide, show 32200/8 = 4025 from by decide, show 32200/9 = 3577 from by decide, show 32200/10 = 3220 from by decide]
    exact comparison_32200
  · rw [show 8000+40*606 = 32240 from by decide]
    simp only [Row, show 32240+40 = 32280 from by decide, show 32240/2 = 16120 from by decide, show 32240/3 = 10746 from by decide, show 32240/4 = 8060 from by decide, show 32240/5 = 6448 from by decide, show 32240/6 = 5373 from by decide, show 32240/7 = 4605 from by decide, show 32240/8 = 4030 from by decide, show 32240/9 = 3582 from by decide, show 32240/10 = 3224 from by decide]
    exact comparison_32240
  · rw [show 8000+40*607 = 32280 from by decide]
    simp only [Row, show 32280+40 = 32320 from by decide, show 32280/2 = 16140 from by decide, show 32280/3 = 10760 from by decide, show 32280/4 = 8070 from by decide, show 32280/5 = 6456 from by decide, show 32280/6 = 5380 from by decide, show 32280/7 = 4611 from by decide, show 32280/8 = 4035 from by decide, show 32280/9 = 3586 from by decide, show 32280/10 = 3228 from by decide]
    exact comparison_32280
  · rw [show 8000+40*608 = 32320 from by decide]
    simp only [Row, show 32320+40 = 32360 from by decide, show 32320/2 = 16160 from by decide, show 32320/3 = 10773 from by decide, show 32320/4 = 8080 from by decide, show 32320/5 = 6464 from by decide, show 32320/6 = 5386 from by decide, show 32320/7 = 4617 from by decide, show 32320/8 = 4040 from by decide, show 32320/9 = 3591 from by decide, show 32320/10 = 3232 from by decide]
    exact comparison_32320
  · rw [show 8000+40*609 = 32360 from by decide]
    simp only [Row, show 32360+40 = 32400 from by decide, show 32360/2 = 16180 from by decide, show 32360/3 = 10786 from by decide, show 32360/4 = 8090 from by decide, show 32360/5 = 6472 from by decide, show 32360/6 = 5393 from by decide, show 32360/7 = 4622 from by decide, show 32360/8 = 4045 from by decide, show 32360/9 = 3595 from by decide, show 32360/10 = 3236 from by decide]
    exact comparison_32360
  · rw [show 8000+40*610 = 32400 from by decide]
    simp only [Row, show 32400+40 = 32440 from by decide, show 32400/2 = 16200 from by decide, show 32400/3 = 10800 from by decide, show 32400/4 = 8100 from by decide, show 32400/5 = 6480 from by decide, show 32400/6 = 5400 from by decide, show 32400/7 = 4628 from by decide, show 32400/8 = 4050 from by decide, show 32400/9 = 3600 from by decide, show 32400/10 = 3240 from by decide]
    exact comparison_32400
  · rw [show 8000+40*611 = 32440 from by decide]
    simp only [Row, show 32440+40 = 32480 from by decide, show 32440/2 = 16220 from by decide, show 32440/3 = 10813 from by decide, show 32440/4 = 8110 from by decide, show 32440/5 = 6488 from by decide, show 32440/6 = 5406 from by decide, show 32440/7 = 4634 from by decide, show 32440/8 = 4055 from by decide, show 32440/9 = 3604 from by decide, show 32440/10 = 3244 from by decide]
    exact comparison_32440
  · rw [show 8000+40*612 = 32480 from by decide]
    simp only [Row, show 32480+40 = 32520 from by decide, show 32480/2 = 16240 from by decide, show 32480/3 = 10826 from by decide, show 32480/4 = 8120 from by decide, show 32480/5 = 6496 from by decide, show 32480/6 = 5413 from by decide, show 32480/7 = 4640 from by decide, show 32480/8 = 4060 from by decide, show 32480/9 = 3608 from by decide, show 32480/10 = 3248 from by decide]
    exact comparison_32480
  · rw [show 8000+40*613 = 32520 from by decide]
    simp only [Row, show 32520+40 = 32560 from by decide, show 32520/2 = 16260 from by decide, show 32520/3 = 10840 from by decide, show 32520/4 = 8130 from by decide, show 32520/5 = 6504 from by decide, show 32520/6 = 5420 from by decide, show 32520/7 = 4645 from by decide, show 32520/8 = 4065 from by decide, show 32520/9 = 3613 from by decide, show 32520/10 = 3252 from by decide]
    exact comparison_32520
  · rw [show 8000+40*614 = 32560 from by decide]
    simp only [Row, show 32560+40 = 32600 from by decide, show 32560/2 = 16280 from by decide, show 32560/3 = 10853 from by decide, show 32560/4 = 8140 from by decide, show 32560/5 = 6512 from by decide, show 32560/6 = 5426 from by decide, show 32560/7 = 4651 from by decide, show 32560/8 = 4070 from by decide, show 32560/9 = 3617 from by decide, show 32560/10 = 3256 from by decide]
    exact comparison_32560
  · rw [show 8000+40*615 = 32600 from by decide]
    simp only [Row, show 32600+40 = 32640 from by decide, show 32600/2 = 16300 from by decide, show 32600/3 = 10866 from by decide, show 32600/4 = 8150 from by decide, show 32600/5 = 6520 from by decide, show 32600/6 = 5433 from by decide, show 32600/7 = 4657 from by decide, show 32600/8 = 4075 from by decide, show 32600/9 = 3622 from by decide, show 32600/10 = 3260 from by decide]
    exact comparison_32600
  · rw [show 8000+40*616 = 32640 from by decide]
    simp only [Row, show 32640+40 = 32680 from by decide, show 32640/2 = 16320 from by decide, show 32640/3 = 10880 from by decide, show 32640/4 = 8160 from by decide, show 32640/5 = 6528 from by decide, show 32640/6 = 5440 from by decide, show 32640/7 = 4662 from by decide, show 32640/8 = 4080 from by decide, show 32640/9 = 3626 from by decide, show 32640/10 = 3264 from by decide]
    exact comparison_32640
  · rw [show 8000+40*617 = 32680 from by decide]
    simp only [Row, show 32680+40 = 32720 from by decide, show 32680/2 = 16340 from by decide, show 32680/3 = 10893 from by decide, show 32680/4 = 8170 from by decide, show 32680/5 = 6536 from by decide, show 32680/6 = 5446 from by decide, show 32680/7 = 4668 from by decide, show 32680/8 = 4085 from by decide, show 32680/9 = 3631 from by decide, show 32680/10 = 3268 from by decide]
    exact comparison_32680
  · rw [show 8000+40*618 = 32720 from by decide]
    simp only [Row, show 32720+40 = 32760 from by decide, show 32720/2 = 16360 from by decide, show 32720/3 = 10906 from by decide, show 32720/4 = 8180 from by decide, show 32720/5 = 6544 from by decide, show 32720/6 = 5453 from by decide, show 32720/7 = 4674 from by decide, show 32720/8 = 4090 from by decide, show 32720/9 = 3635 from by decide, show 32720/10 = 3272 from by decide]
    exact comparison_32720
  · rw [show 8000+40*619 = 32760 from by decide]
    simp only [Row, show 32760+40 = 32800 from by decide, show 32760/2 = 16380 from by decide, show 32760/3 = 10920 from by decide, show 32760/4 = 8190 from by decide, show 32760/5 = 6552 from by decide, show 32760/6 = 5460 from by decide, show 32760/7 = 4680 from by decide, show 32760/8 = 4095 from by decide, show 32760/9 = 3640 from by decide, show 32760/10 = 3276 from by decide]
    exact comparison_32760
  · rw [show 8000+40*620 = 32800 from by decide]
    simp only [Row, show 32800+40 = 32840 from by decide, show 32800/2 = 16400 from by decide, show 32800/3 = 10933 from by decide, show 32800/4 = 8200 from by decide, show 32800/5 = 6560 from by decide, show 32800/6 = 5466 from by decide, show 32800/7 = 4685 from by decide, show 32800/8 = 4100 from by decide, show 32800/9 = 3644 from by decide, show 32800/10 = 3280 from by decide]
    exact comparison_32800
  · rw [show 8000+40*621 = 32840 from by decide]
    simp only [Row, show 32840+40 = 32880 from by decide, show 32840/2 = 16420 from by decide, show 32840/3 = 10946 from by decide, show 32840/4 = 8210 from by decide, show 32840/5 = 6568 from by decide, show 32840/6 = 5473 from by decide, show 32840/7 = 4691 from by decide, show 32840/8 = 4105 from by decide, show 32840/9 = 3648 from by decide, show 32840/10 = 3284 from by decide]
    exact comparison_32840
  · rw [show 8000+40*622 = 32880 from by decide]
    simp only [Row, show 32880+40 = 32920 from by decide, show 32880/2 = 16440 from by decide, show 32880/3 = 10960 from by decide, show 32880/4 = 8220 from by decide, show 32880/5 = 6576 from by decide, show 32880/6 = 5480 from by decide, show 32880/7 = 4697 from by decide, show 32880/8 = 4110 from by decide, show 32880/9 = 3653 from by decide, show 32880/10 = 3288 from by decide]
    exact comparison_32880
  · rw [show 8000+40*623 = 32920 from by decide]
    simp only [Row, show 32920+40 = 32960 from by decide, show 32920/2 = 16460 from by decide, show 32920/3 = 10973 from by decide, show 32920/4 = 8230 from by decide, show 32920/5 = 6584 from by decide, show 32920/6 = 5486 from by decide, show 32920/7 = 4702 from by decide, show 32920/8 = 4115 from by decide, show 32920/9 = 3657 from by decide, show 32920/10 = 3292 from by decide]
    exact comparison_32920
  · rw [show 8000+40*624 = 32960 from by decide]
    simp only [Row, show 32960+40 = 33000 from by decide, show 32960/2 = 16480 from by decide, show 32960/3 = 10986 from by decide, show 32960/4 = 8240 from by decide, show 32960/5 = 6592 from by decide, show 32960/6 = 5493 from by decide, show 32960/7 = 4708 from by decide, show 32960/8 = 4120 from by decide, show 32960/9 = 3662 from by decide, show 32960/10 = 3296 from by decide]
    exact comparison_32960
  · rw [show 8000+40*625 = 33000 from by decide]
    simp only [Row, show 33000+40 = 33040 from by decide, show 33000/2 = 16500 from by decide, show 33000/3 = 11000 from by decide, show 33000/4 = 8250 from by decide, show 33000/5 = 6600 from by decide, show 33000/6 = 5500 from by decide, show 33000/7 = 4714 from by decide, show 33000/8 = 4125 from by decide, show 33000/9 = 3666 from by decide, show 33000/10 = 3300 from by decide]
    exact comparison_33000
  · rw [show 8000+40*626 = 33040 from by decide]
    simp only [Row, show 33040+40 = 33080 from by decide, show 33040/2 = 16520 from by decide, show 33040/3 = 11013 from by decide, show 33040/4 = 8260 from by decide, show 33040/5 = 6608 from by decide, show 33040/6 = 5506 from by decide, show 33040/7 = 4720 from by decide, show 33040/8 = 4130 from by decide, show 33040/9 = 3671 from by decide, show 33040/10 = 3304 from by decide]
    exact comparison_33040
  · rw [show 8000+40*627 = 33080 from by decide]
    simp only [Row, show 33080+40 = 33120 from by decide, show 33080/2 = 16540 from by decide, show 33080/3 = 11026 from by decide, show 33080/4 = 8270 from by decide, show 33080/5 = 6616 from by decide, show 33080/6 = 5513 from by decide, show 33080/7 = 4725 from by decide, show 33080/8 = 4135 from by decide, show 33080/9 = 3675 from by decide, show 33080/10 = 3308 from by decide]
    exact comparison_33080
  · rw [show 8000+40*628 = 33120 from by decide]
    simp only [Row, show 33120+40 = 33160 from by decide, show 33120/2 = 16560 from by decide, show 33120/3 = 11040 from by decide, show 33120/4 = 8280 from by decide, show 33120/5 = 6624 from by decide, show 33120/6 = 5520 from by decide, show 33120/7 = 4731 from by decide, show 33120/8 = 4140 from by decide, show 33120/9 = 3680 from by decide, show 33120/10 = 3312 from by decide]
    exact comparison_33120
  · rw [show 8000+40*629 = 33160 from by decide]
    simp only [Row, show 33160+40 = 33200 from by decide, show 33160/2 = 16580 from by decide, show 33160/3 = 11053 from by decide, show 33160/4 = 8290 from by decide, show 33160/5 = 6632 from by decide, show 33160/6 = 5526 from by decide, show 33160/7 = 4737 from by decide, show 33160/8 = 4145 from by decide, show 33160/9 = 3684 from by decide, show 33160/10 = 3316 from by decide]
    exact comparison_33160
  · rw [show 8000+40*630 = 33200 from by decide]
    simp only [Row, show 33200+40 = 33240 from by decide, show 33200/2 = 16600 from by decide, show 33200/3 = 11066 from by decide, show 33200/4 = 8300 from by decide, show 33200/5 = 6640 from by decide, show 33200/6 = 5533 from by decide, show 33200/7 = 4742 from by decide, show 33200/8 = 4150 from by decide, show 33200/9 = 3688 from by decide, show 33200/10 = 3320 from by decide]
    exact comparison_33200
  · rw [show 8000+40*631 = 33240 from by decide]
    simp only [Row, show 33240+40 = 33280 from by decide, show 33240/2 = 16620 from by decide, show 33240/3 = 11080 from by decide, show 33240/4 = 8310 from by decide, show 33240/5 = 6648 from by decide, show 33240/6 = 5540 from by decide, show 33240/7 = 4748 from by decide, show 33240/8 = 4155 from by decide, show 33240/9 = 3693 from by decide, show 33240/10 = 3324 from by decide]
    exact comparison_33240
  · rw [show 8000+40*632 = 33280 from by decide]
    simp only [Row, show 33280+40 = 33320 from by decide, show 33280/2 = 16640 from by decide, show 33280/3 = 11093 from by decide, show 33280/4 = 8320 from by decide, show 33280/5 = 6656 from by decide, show 33280/6 = 5546 from by decide, show 33280/7 = 4754 from by decide, show 33280/8 = 4160 from by decide, show 33280/9 = 3697 from by decide, show 33280/10 = 3328 from by decide]
    exact comparison_33280
  · rw [show 8000+40*633 = 33320 from by decide]
    simp only [Row, show 33320+40 = 33360 from by decide, show 33320/2 = 16660 from by decide, show 33320/3 = 11106 from by decide, show 33320/4 = 8330 from by decide, show 33320/5 = 6664 from by decide, show 33320/6 = 5553 from by decide, show 33320/7 = 4760 from by decide, show 33320/8 = 4165 from by decide, show 33320/9 = 3702 from by decide, show 33320/10 = 3332 from by decide]
    exact comparison_33320
  · rw [show 8000+40*634 = 33360 from by decide]
    simp only [Row, show 33360+40 = 33400 from by decide, show 33360/2 = 16680 from by decide, show 33360/3 = 11120 from by decide, show 33360/4 = 8340 from by decide, show 33360/5 = 6672 from by decide, show 33360/6 = 5560 from by decide, show 33360/7 = 4765 from by decide, show 33360/8 = 4170 from by decide, show 33360/9 = 3706 from by decide, show 33360/10 = 3336 from by decide]
    exact comparison_33360
  · rw [show 8000+40*635 = 33400 from by decide]
    simp only [Row, show 33400+40 = 33440 from by decide, show 33400/2 = 16700 from by decide, show 33400/3 = 11133 from by decide, show 33400/4 = 8350 from by decide, show 33400/5 = 6680 from by decide, show 33400/6 = 5566 from by decide, show 33400/7 = 4771 from by decide, show 33400/8 = 4175 from by decide, show 33400/9 = 3711 from by decide, show 33400/10 = 3340 from by decide]
    exact comparison_33400
  · rw [show 8000+40*636 = 33440 from by decide]
    simp only [Row, show 33440+40 = 33480 from by decide, show 33440/2 = 16720 from by decide, show 33440/3 = 11146 from by decide, show 33440/4 = 8360 from by decide, show 33440/5 = 6688 from by decide, show 33440/6 = 5573 from by decide, show 33440/7 = 4777 from by decide, show 33440/8 = 4180 from by decide, show 33440/9 = 3715 from by decide, show 33440/10 = 3344 from by decide]
    exact comparison_33440
  · rw [show 8000+40*637 = 33480 from by decide]
    simp only [Row, show 33480+40 = 33520 from by decide, show 33480/2 = 16740 from by decide, show 33480/3 = 11160 from by decide, show 33480/4 = 8370 from by decide, show 33480/5 = 6696 from by decide, show 33480/6 = 5580 from by decide, show 33480/7 = 4782 from by decide, show 33480/8 = 4185 from by decide, show 33480/9 = 3720 from by decide, show 33480/10 = 3348 from by decide]
    exact comparison_33480
  · rw [show 8000+40*638 = 33520 from by decide]
    simp only [Row, show 33520+40 = 33560 from by decide, show 33520/2 = 16760 from by decide, show 33520/3 = 11173 from by decide, show 33520/4 = 8380 from by decide, show 33520/5 = 6704 from by decide, show 33520/6 = 5586 from by decide, show 33520/7 = 4788 from by decide, show 33520/8 = 4190 from by decide, show 33520/9 = 3724 from by decide, show 33520/10 = 3352 from by decide]
    exact comparison_33520
  · rw [show 8000+40*639 = 33560 from by decide]
    simp only [Row, show 33560+40 = 33600 from by decide, show 33560/2 = 16780 from by decide, show 33560/3 = 11186 from by decide, show 33560/4 = 8390 from by decide, show 33560/5 = 6712 from by decide, show 33560/6 = 5593 from by decide, show 33560/7 = 4794 from by decide, show 33560/8 = 4195 from by decide, show 33560/9 = 3728 from by decide, show 33560/10 = 3356 from by decide]
    exact comparison_33560
  · rw [show 8000+40*640 = 33600 from by decide]
    simp only [Row, show 33600+40 = 33640 from by decide, show 33600/2 = 16800 from by decide, show 33600/3 = 11200 from by decide, show 33600/4 = 8400 from by decide, show 33600/5 = 6720 from by decide, show 33600/6 = 5600 from by decide, show 33600/7 = 4800 from by decide, show 33600/8 = 4200 from by decide, show 33600/9 = 3733 from by decide, show 33600/10 = 3360 from by decide]
    exact comparison_33600
  · rw [show 8000+40*641 = 33640 from by decide]
    simp only [Row, show 33640+40 = 33680 from by decide, show 33640/2 = 16820 from by decide, show 33640/3 = 11213 from by decide, show 33640/4 = 8410 from by decide, show 33640/5 = 6728 from by decide, show 33640/6 = 5606 from by decide, show 33640/7 = 4805 from by decide, show 33640/8 = 4205 from by decide, show 33640/9 = 3737 from by decide, show 33640/10 = 3364 from by decide]
    exact comparison_33640
  · rw [show 8000+40*642 = 33680 from by decide]
    simp only [Row, show 33680+40 = 33720 from by decide, show 33680/2 = 16840 from by decide, show 33680/3 = 11226 from by decide, show 33680/4 = 8420 from by decide, show 33680/5 = 6736 from by decide, show 33680/6 = 5613 from by decide, show 33680/7 = 4811 from by decide, show 33680/8 = 4210 from by decide, show 33680/9 = 3742 from by decide, show 33680/10 = 3368 from by decide]
    exact comparison_33680
  · rw [show 8000+40*643 = 33720 from by decide]
    simp only [Row, show 33720+40 = 33760 from by decide, show 33720/2 = 16860 from by decide, show 33720/3 = 11240 from by decide, show 33720/4 = 8430 from by decide, show 33720/5 = 6744 from by decide, show 33720/6 = 5620 from by decide, show 33720/7 = 4817 from by decide, show 33720/8 = 4215 from by decide, show 33720/9 = 3746 from by decide, show 33720/10 = 3372 from by decide]
    exact comparison_33720
  · rw [show 8000+40*644 = 33760 from by decide]
    simp only [Row, show 33760+40 = 33800 from by decide, show 33760/2 = 16880 from by decide, show 33760/3 = 11253 from by decide, show 33760/4 = 8440 from by decide, show 33760/5 = 6752 from by decide, show 33760/6 = 5626 from by decide, show 33760/7 = 4822 from by decide, show 33760/8 = 4220 from by decide, show 33760/9 = 3751 from by decide, show 33760/10 = 3376 from by decide]
    exact comparison_33760
  · rw [show 8000+40*645 = 33800 from by decide]
    simp only [Row, show 33800+40 = 33840 from by decide, show 33800/2 = 16900 from by decide, show 33800/3 = 11266 from by decide, show 33800/4 = 8450 from by decide, show 33800/5 = 6760 from by decide, show 33800/6 = 5633 from by decide, show 33800/7 = 4828 from by decide, show 33800/8 = 4225 from by decide, show 33800/9 = 3755 from by decide, show 33800/10 = 3380 from by decide]
    exact comparison_33800
  · rw [show 8000+40*646 = 33840 from by decide]
    simp only [Row, show 33840+40 = 33880 from by decide, show 33840/2 = 16920 from by decide, show 33840/3 = 11280 from by decide, show 33840/4 = 8460 from by decide, show 33840/5 = 6768 from by decide, show 33840/6 = 5640 from by decide, show 33840/7 = 4834 from by decide, show 33840/8 = 4230 from by decide, show 33840/9 = 3760 from by decide, show 33840/10 = 3384 from by decide]
    exact comparison_33840
  · rw [show 8000+40*647 = 33880 from by decide]
    simp only [Row, show 33880+40 = 33920 from by decide, show 33880/2 = 16940 from by decide, show 33880/3 = 11293 from by decide, show 33880/4 = 8470 from by decide, show 33880/5 = 6776 from by decide, show 33880/6 = 5646 from by decide, show 33880/7 = 4840 from by decide, show 33880/8 = 4235 from by decide, show 33880/9 = 3764 from by decide, show 33880/10 = 3388 from by decide]
    exact comparison_33880
  · rw [show 8000+40*648 = 33920 from by decide]
    simp only [Row, show 33920+40 = 33960 from by decide, show 33920/2 = 16960 from by decide, show 33920/3 = 11306 from by decide, show 33920/4 = 8480 from by decide, show 33920/5 = 6784 from by decide, show 33920/6 = 5653 from by decide, show 33920/7 = 4845 from by decide, show 33920/8 = 4240 from by decide, show 33920/9 = 3768 from by decide, show 33920/10 = 3392 from by decide]
    exact comparison_33920
  · rw [show 8000+40*649 = 33960 from by decide]
    simp only [Row, show 33960+40 = 34000 from by decide, show 33960/2 = 16980 from by decide, show 33960/3 = 11320 from by decide, show 33960/4 = 8490 from by decide, show 33960/5 = 6792 from by decide, show 33960/6 = 5660 from by decide, show 33960/7 = 4851 from by decide, show 33960/8 = 4245 from by decide, show 33960/9 = 3773 from by decide, show 33960/10 = 3396 from by decide]
    exact comparison_33960

private theorem rowGroup_650 (k : ℕ) (h1 : 650 ≤ k) (h2 : k < 700) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*650 = 34000 from by decide]
    simp only [Row, show 34000+40 = 34040 from by decide, show 34000/2 = 17000 from by decide, show 34000/3 = 11333 from by decide, show 34000/4 = 8500 from by decide, show 34000/5 = 6800 from by decide, show 34000/6 = 5666 from by decide, show 34000/7 = 4857 from by decide, show 34000/8 = 4250 from by decide, show 34000/9 = 3777 from by decide, show 34000/10 = 3400 from by decide]
    exact comparison_34000
  · rw [show 8000+40*651 = 34040 from by decide]
    simp only [Row, show 34040+40 = 34080 from by decide, show 34040/2 = 17020 from by decide, show 34040/3 = 11346 from by decide, show 34040/4 = 8510 from by decide, show 34040/5 = 6808 from by decide, show 34040/6 = 5673 from by decide, show 34040/7 = 4862 from by decide, show 34040/8 = 4255 from by decide, show 34040/9 = 3782 from by decide, show 34040/10 = 3404 from by decide]
    exact comparison_34040
  · rw [show 8000+40*652 = 34080 from by decide]
    simp only [Row, show 34080+40 = 34120 from by decide, show 34080/2 = 17040 from by decide, show 34080/3 = 11360 from by decide, show 34080/4 = 8520 from by decide, show 34080/5 = 6816 from by decide, show 34080/6 = 5680 from by decide, show 34080/7 = 4868 from by decide, show 34080/8 = 4260 from by decide, show 34080/9 = 3786 from by decide, show 34080/10 = 3408 from by decide]
    exact comparison_34080
  · rw [show 8000+40*653 = 34120 from by decide]
    simp only [Row, show 34120+40 = 34160 from by decide, show 34120/2 = 17060 from by decide, show 34120/3 = 11373 from by decide, show 34120/4 = 8530 from by decide, show 34120/5 = 6824 from by decide, show 34120/6 = 5686 from by decide, show 34120/7 = 4874 from by decide, show 34120/8 = 4265 from by decide, show 34120/9 = 3791 from by decide, show 34120/10 = 3412 from by decide]
    exact comparison_34120
  · rw [show 8000+40*654 = 34160 from by decide]
    simp only [Row, show 34160+40 = 34200 from by decide, show 34160/2 = 17080 from by decide, show 34160/3 = 11386 from by decide, show 34160/4 = 8540 from by decide, show 34160/5 = 6832 from by decide, show 34160/6 = 5693 from by decide, show 34160/7 = 4880 from by decide, show 34160/8 = 4270 from by decide, show 34160/9 = 3795 from by decide, show 34160/10 = 3416 from by decide]
    exact comparison_34160
  · rw [show 8000+40*655 = 34200 from by decide]
    simp only [Row, show 34200+40 = 34240 from by decide, show 34200/2 = 17100 from by decide, show 34200/3 = 11400 from by decide, show 34200/4 = 8550 from by decide, show 34200/5 = 6840 from by decide, show 34200/6 = 5700 from by decide, show 34200/7 = 4885 from by decide, show 34200/8 = 4275 from by decide, show 34200/9 = 3800 from by decide, show 34200/10 = 3420 from by decide]
    exact comparison_34200
  · rw [show 8000+40*656 = 34240 from by decide]
    simp only [Row, show 34240+40 = 34280 from by decide, show 34240/2 = 17120 from by decide, show 34240/3 = 11413 from by decide, show 34240/4 = 8560 from by decide, show 34240/5 = 6848 from by decide, show 34240/6 = 5706 from by decide, show 34240/7 = 4891 from by decide, show 34240/8 = 4280 from by decide, show 34240/9 = 3804 from by decide, show 34240/10 = 3424 from by decide]
    exact comparison_34240
  · rw [show 8000+40*657 = 34280 from by decide]
    simp only [Row, show 34280+40 = 34320 from by decide, show 34280/2 = 17140 from by decide, show 34280/3 = 11426 from by decide, show 34280/4 = 8570 from by decide, show 34280/5 = 6856 from by decide, show 34280/6 = 5713 from by decide, show 34280/7 = 4897 from by decide, show 34280/8 = 4285 from by decide, show 34280/9 = 3808 from by decide, show 34280/10 = 3428 from by decide]
    exact comparison_34280
  · rw [show 8000+40*658 = 34320 from by decide]
    simp only [Row, show 34320+40 = 34360 from by decide, show 34320/2 = 17160 from by decide, show 34320/3 = 11440 from by decide, show 34320/4 = 8580 from by decide, show 34320/5 = 6864 from by decide, show 34320/6 = 5720 from by decide, show 34320/7 = 4902 from by decide, show 34320/8 = 4290 from by decide, show 34320/9 = 3813 from by decide, show 34320/10 = 3432 from by decide]
    exact comparison_34320
  · rw [show 8000+40*659 = 34360 from by decide]
    simp only [Row, show 34360+40 = 34400 from by decide, show 34360/2 = 17180 from by decide, show 34360/3 = 11453 from by decide, show 34360/4 = 8590 from by decide, show 34360/5 = 6872 from by decide, show 34360/6 = 5726 from by decide, show 34360/7 = 4908 from by decide, show 34360/8 = 4295 from by decide, show 34360/9 = 3817 from by decide, show 34360/10 = 3436 from by decide]
    exact comparison_34360
  · rw [show 8000+40*660 = 34400 from by decide]
    simp only [Row, show 34400+40 = 34440 from by decide, show 34400/2 = 17200 from by decide, show 34400/3 = 11466 from by decide, show 34400/4 = 8600 from by decide, show 34400/5 = 6880 from by decide, show 34400/6 = 5733 from by decide, show 34400/7 = 4914 from by decide, show 34400/8 = 4300 from by decide, show 34400/9 = 3822 from by decide, show 34400/10 = 3440 from by decide]
    exact comparison_34400
  · rw [show 8000+40*661 = 34440 from by decide]
    simp only [Row, show 34440+40 = 34480 from by decide, show 34440/2 = 17220 from by decide, show 34440/3 = 11480 from by decide, show 34440/4 = 8610 from by decide, show 34440/5 = 6888 from by decide, show 34440/6 = 5740 from by decide, show 34440/7 = 4920 from by decide, show 34440/8 = 4305 from by decide, show 34440/9 = 3826 from by decide, show 34440/10 = 3444 from by decide]
    exact comparison_34440
  · rw [show 8000+40*662 = 34480 from by decide]
    simp only [Row, show 34480+40 = 34520 from by decide, show 34480/2 = 17240 from by decide, show 34480/3 = 11493 from by decide, show 34480/4 = 8620 from by decide, show 34480/5 = 6896 from by decide, show 34480/6 = 5746 from by decide, show 34480/7 = 4925 from by decide, show 34480/8 = 4310 from by decide, show 34480/9 = 3831 from by decide, show 34480/10 = 3448 from by decide]
    exact comparison_34480
  · rw [show 8000+40*663 = 34520 from by decide]
    simp only [Row, show 34520+40 = 34560 from by decide, show 34520/2 = 17260 from by decide, show 34520/3 = 11506 from by decide, show 34520/4 = 8630 from by decide, show 34520/5 = 6904 from by decide, show 34520/6 = 5753 from by decide, show 34520/7 = 4931 from by decide, show 34520/8 = 4315 from by decide, show 34520/9 = 3835 from by decide, show 34520/10 = 3452 from by decide]
    exact comparison_34520
  · rw [show 8000+40*664 = 34560 from by decide]
    simp only [Row, show 34560+40 = 34600 from by decide, show 34560/2 = 17280 from by decide, show 34560/3 = 11520 from by decide, show 34560/4 = 8640 from by decide, show 34560/5 = 6912 from by decide, show 34560/6 = 5760 from by decide, show 34560/7 = 4937 from by decide, show 34560/8 = 4320 from by decide, show 34560/9 = 3840 from by decide, show 34560/10 = 3456 from by decide]
    exact comparison_34560
  · rw [show 8000+40*665 = 34600 from by decide]
    simp only [Row, show 34600+40 = 34640 from by decide, show 34600/2 = 17300 from by decide, show 34600/3 = 11533 from by decide, show 34600/4 = 8650 from by decide, show 34600/5 = 6920 from by decide, show 34600/6 = 5766 from by decide, show 34600/7 = 4942 from by decide, show 34600/8 = 4325 from by decide, show 34600/9 = 3844 from by decide, show 34600/10 = 3460 from by decide]
    exact comparison_34600
  · rw [show 8000+40*666 = 34640 from by decide]
    simp only [Row, show 34640+40 = 34680 from by decide, show 34640/2 = 17320 from by decide, show 34640/3 = 11546 from by decide, show 34640/4 = 8660 from by decide, show 34640/5 = 6928 from by decide, show 34640/6 = 5773 from by decide, show 34640/7 = 4948 from by decide, show 34640/8 = 4330 from by decide, show 34640/9 = 3848 from by decide, show 34640/10 = 3464 from by decide]
    exact comparison_34640
  · rw [show 8000+40*667 = 34680 from by decide]
    simp only [Row, show 34680+40 = 34720 from by decide, show 34680/2 = 17340 from by decide, show 34680/3 = 11560 from by decide, show 34680/4 = 8670 from by decide, show 34680/5 = 6936 from by decide, show 34680/6 = 5780 from by decide, show 34680/7 = 4954 from by decide, show 34680/8 = 4335 from by decide, show 34680/9 = 3853 from by decide, show 34680/10 = 3468 from by decide]
    exact comparison_34680
  · rw [show 8000+40*668 = 34720 from by decide]
    simp only [Row, show 34720+40 = 34760 from by decide, show 34720/2 = 17360 from by decide, show 34720/3 = 11573 from by decide, show 34720/4 = 8680 from by decide, show 34720/5 = 6944 from by decide, show 34720/6 = 5786 from by decide, show 34720/7 = 4960 from by decide, show 34720/8 = 4340 from by decide, show 34720/9 = 3857 from by decide, show 34720/10 = 3472 from by decide]
    exact comparison_34720
  · rw [show 8000+40*669 = 34760 from by decide]
    simp only [Row, show 34760+40 = 34800 from by decide, show 34760/2 = 17380 from by decide, show 34760/3 = 11586 from by decide, show 34760/4 = 8690 from by decide, show 34760/5 = 6952 from by decide, show 34760/6 = 5793 from by decide, show 34760/7 = 4965 from by decide, show 34760/8 = 4345 from by decide, show 34760/9 = 3862 from by decide, show 34760/10 = 3476 from by decide]
    exact comparison_34760
  · rw [show 8000+40*670 = 34800 from by decide]
    simp only [Row, show 34800+40 = 34840 from by decide, show 34800/2 = 17400 from by decide, show 34800/3 = 11600 from by decide, show 34800/4 = 8700 from by decide, show 34800/5 = 6960 from by decide, show 34800/6 = 5800 from by decide, show 34800/7 = 4971 from by decide, show 34800/8 = 4350 from by decide, show 34800/9 = 3866 from by decide, show 34800/10 = 3480 from by decide]
    exact comparison_34800
  · rw [show 8000+40*671 = 34840 from by decide]
    simp only [Row, show 34840+40 = 34880 from by decide, show 34840/2 = 17420 from by decide, show 34840/3 = 11613 from by decide, show 34840/4 = 8710 from by decide, show 34840/5 = 6968 from by decide, show 34840/6 = 5806 from by decide, show 34840/7 = 4977 from by decide, show 34840/8 = 4355 from by decide, show 34840/9 = 3871 from by decide, show 34840/10 = 3484 from by decide]
    exact comparison_34840
  · rw [show 8000+40*672 = 34880 from by decide]
    simp only [Row, show 34880+40 = 34920 from by decide, show 34880/2 = 17440 from by decide, show 34880/3 = 11626 from by decide, show 34880/4 = 8720 from by decide, show 34880/5 = 6976 from by decide, show 34880/6 = 5813 from by decide, show 34880/7 = 4982 from by decide, show 34880/8 = 4360 from by decide, show 34880/9 = 3875 from by decide, show 34880/10 = 3488 from by decide]
    exact comparison_34880
  · rw [show 8000+40*673 = 34920 from by decide]
    simp only [Row, show 34920+40 = 34960 from by decide, show 34920/2 = 17460 from by decide, show 34920/3 = 11640 from by decide, show 34920/4 = 8730 from by decide, show 34920/5 = 6984 from by decide, show 34920/6 = 5820 from by decide, show 34920/7 = 4988 from by decide, show 34920/8 = 4365 from by decide, show 34920/9 = 3880 from by decide, show 34920/10 = 3492 from by decide]
    exact comparison_34920
  · rw [show 8000+40*674 = 34960 from by decide]
    simp only [Row, show 34960+40 = 35000 from by decide, show 34960/2 = 17480 from by decide, show 34960/3 = 11653 from by decide, show 34960/4 = 8740 from by decide, show 34960/5 = 6992 from by decide, show 34960/6 = 5826 from by decide, show 34960/7 = 4994 from by decide, show 34960/8 = 4370 from by decide, show 34960/9 = 3884 from by decide, show 34960/10 = 3496 from by decide]
    exact comparison_34960
  · rw [show 8000+40*675 = 35000 from by decide]
    simp only [Row, show 35000+40 = 35040 from by decide, show 35000/2 = 17500 from by decide, show 35000/3 = 11666 from by decide, show 35000/4 = 8750 from by decide, show 35000/5 = 7000 from by decide, show 35000/6 = 5833 from by decide, show 35000/7 = 5000 from by decide, show 35000/8 = 4375 from by decide, show 35000/9 = 3888 from by decide, show 35000/10 = 3500 from by decide]
    exact comparison_35000
  · rw [show 8000+40*676 = 35040 from by decide]
    simp only [Row, show 35040+40 = 35080 from by decide, show 35040/2 = 17520 from by decide, show 35040/3 = 11680 from by decide, show 35040/4 = 8760 from by decide, show 35040/5 = 7008 from by decide, show 35040/6 = 5840 from by decide, show 35040/7 = 5005 from by decide, show 35040/8 = 4380 from by decide, show 35040/9 = 3893 from by decide, show 35040/10 = 3504 from by decide]
    exact comparison_35040
  · rw [show 8000+40*677 = 35080 from by decide]
    simp only [Row, show 35080+40 = 35120 from by decide, show 35080/2 = 17540 from by decide, show 35080/3 = 11693 from by decide, show 35080/4 = 8770 from by decide, show 35080/5 = 7016 from by decide, show 35080/6 = 5846 from by decide, show 35080/7 = 5011 from by decide, show 35080/8 = 4385 from by decide, show 35080/9 = 3897 from by decide, show 35080/10 = 3508 from by decide]
    exact comparison_35080
  · rw [show 8000+40*678 = 35120 from by decide]
    simp only [Row, show 35120+40 = 35160 from by decide, show 35120/2 = 17560 from by decide, show 35120/3 = 11706 from by decide, show 35120/4 = 8780 from by decide, show 35120/5 = 7024 from by decide, show 35120/6 = 5853 from by decide, show 35120/7 = 5017 from by decide, show 35120/8 = 4390 from by decide, show 35120/9 = 3902 from by decide, show 35120/10 = 3512 from by decide]
    exact comparison_35120
  · rw [show 8000+40*679 = 35160 from by decide]
    simp only [Row, show 35160+40 = 35200 from by decide, show 35160/2 = 17580 from by decide, show 35160/3 = 11720 from by decide, show 35160/4 = 8790 from by decide, show 35160/5 = 7032 from by decide, show 35160/6 = 5860 from by decide, show 35160/7 = 5022 from by decide, show 35160/8 = 4395 from by decide, show 35160/9 = 3906 from by decide, show 35160/10 = 3516 from by decide]
    exact comparison_35160
  · rw [show 8000+40*680 = 35200 from by decide]
    simp only [Row, show 35200+40 = 35240 from by decide, show 35200/2 = 17600 from by decide, show 35200/3 = 11733 from by decide, show 35200/4 = 8800 from by decide, show 35200/5 = 7040 from by decide, show 35200/6 = 5866 from by decide, show 35200/7 = 5028 from by decide, show 35200/8 = 4400 from by decide, show 35200/9 = 3911 from by decide, show 35200/10 = 3520 from by decide]
    exact comparison_35200
  · rw [show 8000+40*681 = 35240 from by decide]
    simp only [Row, show 35240+40 = 35280 from by decide, show 35240/2 = 17620 from by decide, show 35240/3 = 11746 from by decide, show 35240/4 = 8810 from by decide, show 35240/5 = 7048 from by decide, show 35240/6 = 5873 from by decide, show 35240/7 = 5034 from by decide, show 35240/8 = 4405 from by decide, show 35240/9 = 3915 from by decide, show 35240/10 = 3524 from by decide]
    exact comparison_35240
  · rw [show 8000+40*682 = 35280 from by decide]
    simp only [Row, show 35280+40 = 35320 from by decide, show 35280/2 = 17640 from by decide, show 35280/3 = 11760 from by decide, show 35280/4 = 8820 from by decide, show 35280/5 = 7056 from by decide, show 35280/6 = 5880 from by decide, show 35280/7 = 5040 from by decide, show 35280/8 = 4410 from by decide, show 35280/9 = 3920 from by decide, show 35280/10 = 3528 from by decide]
    exact comparison_35280
  · rw [show 8000+40*683 = 35320 from by decide]
    simp only [Row, show 35320+40 = 35360 from by decide, show 35320/2 = 17660 from by decide, show 35320/3 = 11773 from by decide, show 35320/4 = 8830 from by decide, show 35320/5 = 7064 from by decide, show 35320/6 = 5886 from by decide, show 35320/7 = 5045 from by decide, show 35320/8 = 4415 from by decide, show 35320/9 = 3924 from by decide, show 35320/10 = 3532 from by decide]
    exact comparison_35320
  · rw [show 8000+40*684 = 35360 from by decide]
    simp only [Row, show 35360+40 = 35400 from by decide, show 35360/2 = 17680 from by decide, show 35360/3 = 11786 from by decide, show 35360/4 = 8840 from by decide, show 35360/5 = 7072 from by decide, show 35360/6 = 5893 from by decide, show 35360/7 = 5051 from by decide, show 35360/8 = 4420 from by decide, show 35360/9 = 3928 from by decide, show 35360/10 = 3536 from by decide]
    exact comparison_35360
  · rw [show 8000+40*685 = 35400 from by decide]
    simp only [Row, show 35400+40 = 35440 from by decide, show 35400/2 = 17700 from by decide, show 35400/3 = 11800 from by decide, show 35400/4 = 8850 from by decide, show 35400/5 = 7080 from by decide, show 35400/6 = 5900 from by decide, show 35400/7 = 5057 from by decide, show 35400/8 = 4425 from by decide, show 35400/9 = 3933 from by decide, show 35400/10 = 3540 from by decide]
    exact comparison_35400
  · rw [show 8000+40*686 = 35440 from by decide]
    simp only [Row, show 35440+40 = 35480 from by decide, show 35440/2 = 17720 from by decide, show 35440/3 = 11813 from by decide, show 35440/4 = 8860 from by decide, show 35440/5 = 7088 from by decide, show 35440/6 = 5906 from by decide, show 35440/7 = 5062 from by decide, show 35440/8 = 4430 from by decide, show 35440/9 = 3937 from by decide, show 35440/10 = 3544 from by decide]
    exact comparison_35440
  · rw [show 8000+40*687 = 35480 from by decide]
    simp only [Row, show 35480+40 = 35520 from by decide, show 35480/2 = 17740 from by decide, show 35480/3 = 11826 from by decide, show 35480/4 = 8870 from by decide, show 35480/5 = 7096 from by decide, show 35480/6 = 5913 from by decide, show 35480/7 = 5068 from by decide, show 35480/8 = 4435 from by decide, show 35480/9 = 3942 from by decide, show 35480/10 = 3548 from by decide]
    exact comparison_35480
  · rw [show 8000+40*688 = 35520 from by decide]
    simp only [Row, show 35520+40 = 35560 from by decide, show 35520/2 = 17760 from by decide, show 35520/3 = 11840 from by decide, show 35520/4 = 8880 from by decide, show 35520/5 = 7104 from by decide, show 35520/6 = 5920 from by decide, show 35520/7 = 5074 from by decide, show 35520/8 = 4440 from by decide, show 35520/9 = 3946 from by decide, show 35520/10 = 3552 from by decide]
    exact comparison_35520
  · rw [show 8000+40*689 = 35560 from by decide]
    simp only [Row, show 35560+40 = 35600 from by decide, show 35560/2 = 17780 from by decide, show 35560/3 = 11853 from by decide, show 35560/4 = 8890 from by decide, show 35560/5 = 7112 from by decide, show 35560/6 = 5926 from by decide, show 35560/7 = 5080 from by decide, show 35560/8 = 4445 from by decide, show 35560/9 = 3951 from by decide, show 35560/10 = 3556 from by decide]
    exact comparison_35560
  · rw [show 8000+40*690 = 35600 from by decide]
    simp only [Row, show 35600+40 = 35640 from by decide, show 35600/2 = 17800 from by decide, show 35600/3 = 11866 from by decide, show 35600/4 = 8900 from by decide, show 35600/5 = 7120 from by decide, show 35600/6 = 5933 from by decide, show 35600/7 = 5085 from by decide, show 35600/8 = 4450 from by decide, show 35600/9 = 3955 from by decide, show 35600/10 = 3560 from by decide]
    exact comparison_35600
  · rw [show 8000+40*691 = 35640 from by decide]
    simp only [Row, show 35640+40 = 35680 from by decide, show 35640/2 = 17820 from by decide, show 35640/3 = 11880 from by decide, show 35640/4 = 8910 from by decide, show 35640/5 = 7128 from by decide, show 35640/6 = 5940 from by decide, show 35640/7 = 5091 from by decide, show 35640/8 = 4455 from by decide, show 35640/9 = 3960 from by decide, show 35640/10 = 3564 from by decide]
    exact comparison_35640
  · rw [show 8000+40*692 = 35680 from by decide]
    simp only [Row, show 35680+40 = 35720 from by decide, show 35680/2 = 17840 from by decide, show 35680/3 = 11893 from by decide, show 35680/4 = 8920 from by decide, show 35680/5 = 7136 from by decide, show 35680/6 = 5946 from by decide, show 35680/7 = 5097 from by decide, show 35680/8 = 4460 from by decide, show 35680/9 = 3964 from by decide, show 35680/10 = 3568 from by decide]
    exact comparison_35680
  · rw [show 8000+40*693 = 35720 from by decide]
    simp only [Row, show 35720+40 = 35760 from by decide, show 35720/2 = 17860 from by decide, show 35720/3 = 11906 from by decide, show 35720/4 = 8930 from by decide, show 35720/5 = 7144 from by decide, show 35720/6 = 5953 from by decide, show 35720/7 = 5102 from by decide, show 35720/8 = 4465 from by decide, show 35720/9 = 3968 from by decide, show 35720/10 = 3572 from by decide]
    exact comparison_35720
  · rw [show 8000+40*694 = 35760 from by decide]
    simp only [Row, show 35760+40 = 35800 from by decide, show 35760/2 = 17880 from by decide, show 35760/3 = 11920 from by decide, show 35760/4 = 8940 from by decide, show 35760/5 = 7152 from by decide, show 35760/6 = 5960 from by decide, show 35760/7 = 5108 from by decide, show 35760/8 = 4470 from by decide, show 35760/9 = 3973 from by decide, show 35760/10 = 3576 from by decide]
    exact comparison_35760
  · rw [show 8000+40*695 = 35800 from by decide]
    simp only [Row, show 35800+40 = 35840 from by decide, show 35800/2 = 17900 from by decide, show 35800/3 = 11933 from by decide, show 35800/4 = 8950 from by decide, show 35800/5 = 7160 from by decide, show 35800/6 = 5966 from by decide, show 35800/7 = 5114 from by decide, show 35800/8 = 4475 from by decide, show 35800/9 = 3977 from by decide, show 35800/10 = 3580 from by decide]
    exact comparison_35800
  · rw [show 8000+40*696 = 35840 from by decide]
    simp only [Row, show 35840+40 = 35880 from by decide, show 35840/2 = 17920 from by decide, show 35840/3 = 11946 from by decide, show 35840/4 = 8960 from by decide, show 35840/5 = 7168 from by decide, show 35840/6 = 5973 from by decide, show 35840/7 = 5120 from by decide, show 35840/8 = 4480 from by decide, show 35840/9 = 3982 from by decide, show 35840/10 = 3584 from by decide]
    exact comparison_35840
  · rw [show 8000+40*697 = 35880 from by decide]
    simp only [Row, show 35880+40 = 35920 from by decide, show 35880/2 = 17940 from by decide, show 35880/3 = 11960 from by decide, show 35880/4 = 8970 from by decide, show 35880/5 = 7176 from by decide, show 35880/6 = 5980 from by decide, show 35880/7 = 5125 from by decide, show 35880/8 = 4485 from by decide, show 35880/9 = 3986 from by decide, show 35880/10 = 3588 from by decide]
    exact comparison_35880
  · rw [show 8000+40*698 = 35920 from by decide]
    simp only [Row, show 35920+40 = 35960 from by decide, show 35920/2 = 17960 from by decide, show 35920/3 = 11973 from by decide, show 35920/4 = 8980 from by decide, show 35920/5 = 7184 from by decide, show 35920/6 = 5986 from by decide, show 35920/7 = 5131 from by decide, show 35920/8 = 4490 from by decide, show 35920/9 = 3991 from by decide, show 35920/10 = 3592 from by decide]
    exact comparison_35920
  · rw [show 8000+40*699 = 35960 from by decide]
    simp only [Row, show 35960+40 = 36000 from by decide, show 35960/2 = 17980 from by decide, show 35960/3 = 11986 from by decide, show 35960/4 = 8990 from by decide, show 35960/5 = 7192 from by decide, show 35960/6 = 5993 from by decide, show 35960/7 = 5137 from by decide, show 35960/8 = 4495 from by decide, show 35960/9 = 3995 from by decide, show 35960/10 = 3596 from by decide]
    exact comparison_35960

private theorem rowGroup_700 (k : ℕ) (h1 : 700 ≤ k) (h2 : k < 750) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*700 = 36000 from by decide]
    simp only [Row, show 36000+40 = 36040 from by decide, show 36000/2 = 18000 from by decide, show 36000/3 = 12000 from by decide, show 36000/4 = 9000 from by decide, show 36000/5 = 7200 from by decide, show 36000/6 = 6000 from by decide, show 36000/7 = 5142 from by decide, show 36000/8 = 4500 from by decide, show 36000/9 = 4000 from by decide, show 36000/10 = 3600 from by decide]
    exact comparison_36000
  · rw [show 8000+40*701 = 36040 from by decide]
    simp only [Row, show 36040+40 = 36080 from by decide, show 36040/2 = 18020 from by decide, show 36040/3 = 12013 from by decide, show 36040/4 = 9010 from by decide, show 36040/5 = 7208 from by decide, show 36040/6 = 6006 from by decide, show 36040/7 = 5148 from by decide, show 36040/8 = 4505 from by decide, show 36040/9 = 4004 from by decide, show 36040/10 = 3604 from by decide]
    exact comparison_36040
  · rw [show 8000+40*702 = 36080 from by decide]
    simp only [Row, show 36080+40 = 36120 from by decide, show 36080/2 = 18040 from by decide, show 36080/3 = 12026 from by decide, show 36080/4 = 9020 from by decide, show 36080/5 = 7216 from by decide, show 36080/6 = 6013 from by decide, show 36080/7 = 5154 from by decide, show 36080/8 = 4510 from by decide, show 36080/9 = 4008 from by decide, show 36080/10 = 3608 from by decide]
    exact comparison_36080
  · rw [show 8000+40*703 = 36120 from by decide]
    simp only [Row, show 36120+40 = 36160 from by decide, show 36120/2 = 18060 from by decide, show 36120/3 = 12040 from by decide, show 36120/4 = 9030 from by decide, show 36120/5 = 7224 from by decide, show 36120/6 = 6020 from by decide, show 36120/7 = 5160 from by decide, show 36120/8 = 4515 from by decide, show 36120/9 = 4013 from by decide, show 36120/10 = 3612 from by decide]
    exact comparison_36120
  · rw [show 8000+40*704 = 36160 from by decide]
    simp only [Row, show 36160+40 = 36200 from by decide, show 36160/2 = 18080 from by decide, show 36160/3 = 12053 from by decide, show 36160/4 = 9040 from by decide, show 36160/5 = 7232 from by decide, show 36160/6 = 6026 from by decide, show 36160/7 = 5165 from by decide, show 36160/8 = 4520 from by decide, show 36160/9 = 4017 from by decide, show 36160/10 = 3616 from by decide]
    exact comparison_36160
  · rw [show 8000+40*705 = 36200 from by decide]
    simp only [Row, show 36200+40 = 36240 from by decide, show 36200/2 = 18100 from by decide, show 36200/3 = 12066 from by decide, show 36200/4 = 9050 from by decide, show 36200/5 = 7240 from by decide, show 36200/6 = 6033 from by decide, show 36200/7 = 5171 from by decide, show 36200/8 = 4525 from by decide, show 36200/9 = 4022 from by decide, show 36200/10 = 3620 from by decide]
    exact comparison_36200
  · rw [show 8000+40*706 = 36240 from by decide]
    simp only [Row, show 36240+40 = 36280 from by decide, show 36240/2 = 18120 from by decide, show 36240/3 = 12080 from by decide, show 36240/4 = 9060 from by decide, show 36240/5 = 7248 from by decide, show 36240/6 = 6040 from by decide, show 36240/7 = 5177 from by decide, show 36240/8 = 4530 from by decide, show 36240/9 = 4026 from by decide, show 36240/10 = 3624 from by decide]
    exact comparison_36240
  · rw [show 8000+40*707 = 36280 from by decide]
    simp only [Row, show 36280+40 = 36320 from by decide, show 36280/2 = 18140 from by decide, show 36280/3 = 12093 from by decide, show 36280/4 = 9070 from by decide, show 36280/5 = 7256 from by decide, show 36280/6 = 6046 from by decide, show 36280/7 = 5182 from by decide, show 36280/8 = 4535 from by decide, show 36280/9 = 4031 from by decide, show 36280/10 = 3628 from by decide]
    exact comparison_36280
  · rw [show 8000+40*708 = 36320 from by decide]
    simp only [Row, show 36320+40 = 36360 from by decide, show 36320/2 = 18160 from by decide, show 36320/3 = 12106 from by decide, show 36320/4 = 9080 from by decide, show 36320/5 = 7264 from by decide, show 36320/6 = 6053 from by decide, show 36320/7 = 5188 from by decide, show 36320/8 = 4540 from by decide, show 36320/9 = 4035 from by decide, show 36320/10 = 3632 from by decide]
    exact comparison_36320
  · rw [show 8000+40*709 = 36360 from by decide]
    simp only [Row, show 36360+40 = 36400 from by decide, show 36360/2 = 18180 from by decide, show 36360/3 = 12120 from by decide, show 36360/4 = 9090 from by decide, show 36360/5 = 7272 from by decide, show 36360/6 = 6060 from by decide, show 36360/7 = 5194 from by decide, show 36360/8 = 4545 from by decide, show 36360/9 = 4040 from by decide, show 36360/10 = 3636 from by decide]
    exact comparison_36360
  · rw [show 8000+40*710 = 36400 from by decide]
    simp only [Row, show 36400+40 = 36440 from by decide, show 36400/2 = 18200 from by decide, show 36400/3 = 12133 from by decide, show 36400/4 = 9100 from by decide, show 36400/5 = 7280 from by decide, show 36400/6 = 6066 from by decide, show 36400/7 = 5200 from by decide, show 36400/8 = 4550 from by decide, show 36400/9 = 4044 from by decide, show 36400/10 = 3640 from by decide]
    exact comparison_36400
  · rw [show 8000+40*711 = 36440 from by decide]
    simp only [Row, show 36440+40 = 36480 from by decide, show 36440/2 = 18220 from by decide, show 36440/3 = 12146 from by decide, show 36440/4 = 9110 from by decide, show 36440/5 = 7288 from by decide, show 36440/6 = 6073 from by decide, show 36440/7 = 5205 from by decide, show 36440/8 = 4555 from by decide, show 36440/9 = 4048 from by decide, show 36440/10 = 3644 from by decide]
    exact comparison_36440
  · rw [show 8000+40*712 = 36480 from by decide]
    simp only [Row, show 36480+40 = 36520 from by decide, show 36480/2 = 18240 from by decide, show 36480/3 = 12160 from by decide, show 36480/4 = 9120 from by decide, show 36480/5 = 7296 from by decide, show 36480/6 = 6080 from by decide, show 36480/7 = 5211 from by decide, show 36480/8 = 4560 from by decide, show 36480/9 = 4053 from by decide, show 36480/10 = 3648 from by decide]
    exact comparison_36480
  · rw [show 8000+40*713 = 36520 from by decide]
    simp only [Row, show 36520+40 = 36560 from by decide, show 36520/2 = 18260 from by decide, show 36520/3 = 12173 from by decide, show 36520/4 = 9130 from by decide, show 36520/5 = 7304 from by decide, show 36520/6 = 6086 from by decide, show 36520/7 = 5217 from by decide, show 36520/8 = 4565 from by decide, show 36520/9 = 4057 from by decide, show 36520/10 = 3652 from by decide]
    exact comparison_36520
  · rw [show 8000+40*714 = 36560 from by decide]
    simp only [Row, show 36560+40 = 36600 from by decide, show 36560/2 = 18280 from by decide, show 36560/3 = 12186 from by decide, show 36560/4 = 9140 from by decide, show 36560/5 = 7312 from by decide, show 36560/6 = 6093 from by decide, show 36560/7 = 5222 from by decide, show 36560/8 = 4570 from by decide, show 36560/9 = 4062 from by decide, show 36560/10 = 3656 from by decide]
    exact comparison_36560
  · rw [show 8000+40*715 = 36600 from by decide]
    simp only [Row, show 36600+40 = 36640 from by decide, show 36600/2 = 18300 from by decide, show 36600/3 = 12200 from by decide, show 36600/4 = 9150 from by decide, show 36600/5 = 7320 from by decide, show 36600/6 = 6100 from by decide, show 36600/7 = 5228 from by decide, show 36600/8 = 4575 from by decide, show 36600/9 = 4066 from by decide, show 36600/10 = 3660 from by decide]
    exact comparison_36600
  · rw [show 8000+40*716 = 36640 from by decide]
    simp only [Row, show 36640+40 = 36680 from by decide, show 36640/2 = 18320 from by decide, show 36640/3 = 12213 from by decide, show 36640/4 = 9160 from by decide, show 36640/5 = 7328 from by decide, show 36640/6 = 6106 from by decide, show 36640/7 = 5234 from by decide, show 36640/8 = 4580 from by decide, show 36640/9 = 4071 from by decide, show 36640/10 = 3664 from by decide]
    exact comparison_36640
  · rw [show 8000+40*717 = 36680 from by decide]
    simp only [Row, show 36680+40 = 36720 from by decide, show 36680/2 = 18340 from by decide, show 36680/3 = 12226 from by decide, show 36680/4 = 9170 from by decide, show 36680/5 = 7336 from by decide, show 36680/6 = 6113 from by decide, show 36680/7 = 5240 from by decide, show 36680/8 = 4585 from by decide, show 36680/9 = 4075 from by decide, show 36680/10 = 3668 from by decide]
    exact comparison_36680
  · rw [show 8000+40*718 = 36720 from by decide]
    simp only [Row, show 36720+40 = 36760 from by decide, show 36720/2 = 18360 from by decide, show 36720/3 = 12240 from by decide, show 36720/4 = 9180 from by decide, show 36720/5 = 7344 from by decide, show 36720/6 = 6120 from by decide, show 36720/7 = 5245 from by decide, show 36720/8 = 4590 from by decide, show 36720/9 = 4080 from by decide, show 36720/10 = 3672 from by decide]
    exact comparison_36720
  · rw [show 8000+40*719 = 36760 from by decide]
    simp only [Row, show 36760+40 = 36800 from by decide, show 36760/2 = 18380 from by decide, show 36760/3 = 12253 from by decide, show 36760/4 = 9190 from by decide, show 36760/5 = 7352 from by decide, show 36760/6 = 6126 from by decide, show 36760/7 = 5251 from by decide, show 36760/8 = 4595 from by decide, show 36760/9 = 4084 from by decide, show 36760/10 = 3676 from by decide]
    exact comparison_36760
  · rw [show 8000+40*720 = 36800 from by decide]
    simp only [Row, show 36800+40 = 36840 from by decide, show 36800/2 = 18400 from by decide, show 36800/3 = 12266 from by decide, show 36800/4 = 9200 from by decide, show 36800/5 = 7360 from by decide, show 36800/6 = 6133 from by decide, show 36800/7 = 5257 from by decide, show 36800/8 = 4600 from by decide, show 36800/9 = 4088 from by decide, show 36800/10 = 3680 from by decide]
    exact comparison_36800
  · rw [show 8000+40*721 = 36840 from by decide]
    simp only [Row, show 36840+40 = 36880 from by decide, show 36840/2 = 18420 from by decide, show 36840/3 = 12280 from by decide, show 36840/4 = 9210 from by decide, show 36840/5 = 7368 from by decide, show 36840/6 = 6140 from by decide, show 36840/7 = 5262 from by decide, show 36840/8 = 4605 from by decide, show 36840/9 = 4093 from by decide, show 36840/10 = 3684 from by decide]
    exact comparison_36840
  · rw [show 8000+40*722 = 36880 from by decide]
    simp only [Row, show 36880+40 = 36920 from by decide, show 36880/2 = 18440 from by decide, show 36880/3 = 12293 from by decide, show 36880/4 = 9220 from by decide, show 36880/5 = 7376 from by decide, show 36880/6 = 6146 from by decide, show 36880/7 = 5268 from by decide, show 36880/8 = 4610 from by decide, show 36880/9 = 4097 from by decide, show 36880/10 = 3688 from by decide]
    exact comparison_36880
  · rw [show 8000+40*723 = 36920 from by decide]
    simp only [Row, show 36920+40 = 36960 from by decide, show 36920/2 = 18460 from by decide, show 36920/3 = 12306 from by decide, show 36920/4 = 9230 from by decide, show 36920/5 = 7384 from by decide, show 36920/6 = 6153 from by decide, show 36920/7 = 5274 from by decide, show 36920/8 = 4615 from by decide, show 36920/9 = 4102 from by decide, show 36920/10 = 3692 from by decide]
    exact comparison_36920
  · rw [show 8000+40*724 = 36960 from by decide]
    simp only [Row, show 36960+40 = 37000 from by decide, show 36960/2 = 18480 from by decide, show 36960/3 = 12320 from by decide, show 36960/4 = 9240 from by decide, show 36960/5 = 7392 from by decide, show 36960/6 = 6160 from by decide, show 36960/7 = 5280 from by decide, show 36960/8 = 4620 from by decide, show 36960/9 = 4106 from by decide, show 36960/10 = 3696 from by decide]
    exact comparison_36960
  · rw [show 8000+40*725 = 37000 from by decide]
    simp only [Row, show 37000+40 = 37040 from by decide, show 37000/2 = 18500 from by decide, show 37000/3 = 12333 from by decide, show 37000/4 = 9250 from by decide, show 37000/5 = 7400 from by decide, show 37000/6 = 6166 from by decide, show 37000/7 = 5285 from by decide, show 37000/8 = 4625 from by decide, show 37000/9 = 4111 from by decide, show 37000/10 = 3700 from by decide]
    exact comparison_37000
  · rw [show 8000+40*726 = 37040 from by decide]
    simp only [Row, show 37040+40 = 37080 from by decide, show 37040/2 = 18520 from by decide, show 37040/3 = 12346 from by decide, show 37040/4 = 9260 from by decide, show 37040/5 = 7408 from by decide, show 37040/6 = 6173 from by decide, show 37040/7 = 5291 from by decide, show 37040/8 = 4630 from by decide, show 37040/9 = 4115 from by decide, show 37040/10 = 3704 from by decide]
    exact comparison_37040
  · rw [show 8000+40*727 = 37080 from by decide]
    simp only [Row, show 37080+40 = 37120 from by decide, show 37080/2 = 18540 from by decide, show 37080/3 = 12360 from by decide, show 37080/4 = 9270 from by decide, show 37080/5 = 7416 from by decide, show 37080/6 = 6180 from by decide, show 37080/7 = 5297 from by decide, show 37080/8 = 4635 from by decide, show 37080/9 = 4120 from by decide, show 37080/10 = 3708 from by decide]
    exact comparison_37080
  · rw [show 8000+40*728 = 37120 from by decide]
    simp only [Row, show 37120+40 = 37160 from by decide, show 37120/2 = 18560 from by decide, show 37120/3 = 12373 from by decide, show 37120/4 = 9280 from by decide, show 37120/5 = 7424 from by decide, show 37120/6 = 6186 from by decide, show 37120/7 = 5302 from by decide, show 37120/8 = 4640 from by decide, show 37120/9 = 4124 from by decide, show 37120/10 = 3712 from by decide]
    exact comparison_37120
  · rw [show 8000+40*729 = 37160 from by decide]
    simp only [Row, show 37160+40 = 37200 from by decide, show 37160/2 = 18580 from by decide, show 37160/3 = 12386 from by decide, show 37160/4 = 9290 from by decide, show 37160/5 = 7432 from by decide, show 37160/6 = 6193 from by decide, show 37160/7 = 5308 from by decide, show 37160/8 = 4645 from by decide, show 37160/9 = 4128 from by decide, show 37160/10 = 3716 from by decide]
    exact comparison_37160
  · rw [show 8000+40*730 = 37200 from by decide]
    simp only [Row, show 37200+40 = 37240 from by decide, show 37200/2 = 18600 from by decide, show 37200/3 = 12400 from by decide, show 37200/4 = 9300 from by decide, show 37200/5 = 7440 from by decide, show 37200/6 = 6200 from by decide, show 37200/7 = 5314 from by decide, show 37200/8 = 4650 from by decide, show 37200/9 = 4133 from by decide, show 37200/10 = 3720 from by decide]
    exact comparison_37200
  · rw [show 8000+40*731 = 37240 from by decide]
    simp only [Row, show 37240+40 = 37280 from by decide, show 37240/2 = 18620 from by decide, show 37240/3 = 12413 from by decide, show 37240/4 = 9310 from by decide, show 37240/5 = 7448 from by decide, show 37240/6 = 6206 from by decide, show 37240/7 = 5320 from by decide, show 37240/8 = 4655 from by decide, show 37240/9 = 4137 from by decide, show 37240/10 = 3724 from by decide]
    exact comparison_37240
  · rw [show 8000+40*732 = 37280 from by decide]
    simp only [Row, show 37280+40 = 37320 from by decide, show 37280/2 = 18640 from by decide, show 37280/3 = 12426 from by decide, show 37280/4 = 9320 from by decide, show 37280/5 = 7456 from by decide, show 37280/6 = 6213 from by decide, show 37280/7 = 5325 from by decide, show 37280/8 = 4660 from by decide, show 37280/9 = 4142 from by decide, show 37280/10 = 3728 from by decide]
    exact comparison_37280
  · rw [show 8000+40*733 = 37320 from by decide]
    simp only [Row, show 37320+40 = 37360 from by decide, show 37320/2 = 18660 from by decide, show 37320/3 = 12440 from by decide, show 37320/4 = 9330 from by decide, show 37320/5 = 7464 from by decide, show 37320/6 = 6220 from by decide, show 37320/7 = 5331 from by decide, show 37320/8 = 4665 from by decide, show 37320/9 = 4146 from by decide, show 37320/10 = 3732 from by decide]
    exact comparison_37320
  · rw [show 8000+40*734 = 37360 from by decide]
    simp only [Row, show 37360+40 = 37400 from by decide, show 37360/2 = 18680 from by decide, show 37360/3 = 12453 from by decide, show 37360/4 = 9340 from by decide, show 37360/5 = 7472 from by decide, show 37360/6 = 6226 from by decide, show 37360/7 = 5337 from by decide, show 37360/8 = 4670 from by decide, show 37360/9 = 4151 from by decide, show 37360/10 = 3736 from by decide]
    exact comparison_37360
  · rw [show 8000+40*735 = 37400 from by decide]
    simp only [Row, show 37400+40 = 37440 from by decide, show 37400/2 = 18700 from by decide, show 37400/3 = 12466 from by decide, show 37400/4 = 9350 from by decide, show 37400/5 = 7480 from by decide, show 37400/6 = 6233 from by decide, show 37400/7 = 5342 from by decide, show 37400/8 = 4675 from by decide, show 37400/9 = 4155 from by decide, show 37400/10 = 3740 from by decide]
    exact comparison_37400
  · rw [show 8000+40*736 = 37440 from by decide]
    simp only [Row, show 37440+40 = 37480 from by decide, show 37440/2 = 18720 from by decide, show 37440/3 = 12480 from by decide, show 37440/4 = 9360 from by decide, show 37440/5 = 7488 from by decide, show 37440/6 = 6240 from by decide, show 37440/7 = 5348 from by decide, show 37440/8 = 4680 from by decide, show 37440/9 = 4160 from by decide, show 37440/10 = 3744 from by decide]
    exact comparison_37440
  · rw [show 8000+40*737 = 37480 from by decide]
    simp only [Row, show 37480+40 = 37520 from by decide, show 37480/2 = 18740 from by decide, show 37480/3 = 12493 from by decide, show 37480/4 = 9370 from by decide, show 37480/5 = 7496 from by decide, show 37480/6 = 6246 from by decide, show 37480/7 = 5354 from by decide, show 37480/8 = 4685 from by decide, show 37480/9 = 4164 from by decide, show 37480/10 = 3748 from by decide]
    exact comparison_37480
  · rw [show 8000+40*738 = 37520 from by decide]
    simp only [Row, show 37520+40 = 37560 from by decide, show 37520/2 = 18760 from by decide, show 37520/3 = 12506 from by decide, show 37520/4 = 9380 from by decide, show 37520/5 = 7504 from by decide, show 37520/6 = 6253 from by decide, show 37520/7 = 5360 from by decide, show 37520/8 = 4690 from by decide, show 37520/9 = 4168 from by decide, show 37520/10 = 3752 from by decide]
    exact comparison_37520
  · rw [show 8000+40*739 = 37560 from by decide]
    simp only [Row, show 37560+40 = 37600 from by decide, show 37560/2 = 18780 from by decide, show 37560/3 = 12520 from by decide, show 37560/4 = 9390 from by decide, show 37560/5 = 7512 from by decide, show 37560/6 = 6260 from by decide, show 37560/7 = 5365 from by decide, show 37560/8 = 4695 from by decide, show 37560/9 = 4173 from by decide, show 37560/10 = 3756 from by decide]
    exact comparison_37560
  · rw [show 8000+40*740 = 37600 from by decide]
    simp only [Row, show 37600+40 = 37640 from by decide, show 37600/2 = 18800 from by decide, show 37600/3 = 12533 from by decide, show 37600/4 = 9400 from by decide, show 37600/5 = 7520 from by decide, show 37600/6 = 6266 from by decide, show 37600/7 = 5371 from by decide, show 37600/8 = 4700 from by decide, show 37600/9 = 4177 from by decide, show 37600/10 = 3760 from by decide]
    exact comparison_37600
  · rw [show 8000+40*741 = 37640 from by decide]
    simp only [Row, show 37640+40 = 37680 from by decide, show 37640/2 = 18820 from by decide, show 37640/3 = 12546 from by decide, show 37640/4 = 9410 from by decide, show 37640/5 = 7528 from by decide, show 37640/6 = 6273 from by decide, show 37640/7 = 5377 from by decide, show 37640/8 = 4705 from by decide, show 37640/9 = 4182 from by decide, show 37640/10 = 3764 from by decide]
    exact comparison_37640
  · rw [show 8000+40*742 = 37680 from by decide]
    simp only [Row, show 37680+40 = 37720 from by decide, show 37680/2 = 18840 from by decide, show 37680/3 = 12560 from by decide, show 37680/4 = 9420 from by decide, show 37680/5 = 7536 from by decide, show 37680/6 = 6280 from by decide, show 37680/7 = 5382 from by decide, show 37680/8 = 4710 from by decide, show 37680/9 = 4186 from by decide, show 37680/10 = 3768 from by decide]
    exact comparison_37680
  · rw [show 8000+40*743 = 37720 from by decide]
    simp only [Row, show 37720+40 = 37760 from by decide, show 37720/2 = 18860 from by decide, show 37720/3 = 12573 from by decide, show 37720/4 = 9430 from by decide, show 37720/5 = 7544 from by decide, show 37720/6 = 6286 from by decide, show 37720/7 = 5388 from by decide, show 37720/8 = 4715 from by decide, show 37720/9 = 4191 from by decide, show 37720/10 = 3772 from by decide]
    exact comparison_37720
  · rw [show 8000+40*744 = 37760 from by decide]
    simp only [Row, show 37760+40 = 37800 from by decide, show 37760/2 = 18880 from by decide, show 37760/3 = 12586 from by decide, show 37760/4 = 9440 from by decide, show 37760/5 = 7552 from by decide, show 37760/6 = 6293 from by decide, show 37760/7 = 5394 from by decide, show 37760/8 = 4720 from by decide, show 37760/9 = 4195 from by decide, show 37760/10 = 3776 from by decide]
    exact comparison_37760
  · rw [show 8000+40*745 = 37800 from by decide]
    simp only [Row, show 37800+40 = 37840 from by decide, show 37800/2 = 18900 from by decide, show 37800/3 = 12600 from by decide, show 37800/4 = 9450 from by decide, show 37800/5 = 7560 from by decide, show 37800/6 = 6300 from by decide, show 37800/7 = 5400 from by decide, show 37800/8 = 4725 from by decide, show 37800/9 = 4200 from by decide, show 37800/10 = 3780 from by decide]
    exact comparison_37800
  · rw [show 8000+40*746 = 37840 from by decide]
    simp only [Row, show 37840+40 = 37880 from by decide, show 37840/2 = 18920 from by decide, show 37840/3 = 12613 from by decide, show 37840/4 = 9460 from by decide, show 37840/5 = 7568 from by decide, show 37840/6 = 6306 from by decide, show 37840/7 = 5405 from by decide, show 37840/8 = 4730 from by decide, show 37840/9 = 4204 from by decide, show 37840/10 = 3784 from by decide]
    exact comparison_37840
  · rw [show 8000+40*747 = 37880 from by decide]
    simp only [Row, show 37880+40 = 37920 from by decide, show 37880/2 = 18940 from by decide, show 37880/3 = 12626 from by decide, show 37880/4 = 9470 from by decide, show 37880/5 = 7576 from by decide, show 37880/6 = 6313 from by decide, show 37880/7 = 5411 from by decide, show 37880/8 = 4735 from by decide, show 37880/9 = 4208 from by decide, show 37880/10 = 3788 from by decide]
    exact comparison_37880
  · rw [show 8000+40*748 = 37920 from by decide]
    simp only [Row, show 37920+40 = 37960 from by decide, show 37920/2 = 18960 from by decide, show 37920/3 = 12640 from by decide, show 37920/4 = 9480 from by decide, show 37920/5 = 7584 from by decide, show 37920/6 = 6320 from by decide, show 37920/7 = 5417 from by decide, show 37920/8 = 4740 from by decide, show 37920/9 = 4213 from by decide, show 37920/10 = 3792 from by decide]
    exact comparison_37920
  · rw [show 8000+40*749 = 37960 from by decide]
    simp only [Row, show 37960+40 = 38000 from by decide, show 37960/2 = 18980 from by decide, show 37960/3 = 12653 from by decide, show 37960/4 = 9490 from by decide, show 37960/5 = 7592 from by decide, show 37960/6 = 6326 from by decide, show 37960/7 = 5422 from by decide, show 37960/8 = 4745 from by decide, show 37960/9 = 4217 from by decide, show 37960/10 = 3796 from by decide]
    exact comparison_37960

private theorem rowGroup_750 (k : ℕ) (h1 : 750 ≤ k) (h2 : k < 800) : Row (8000+40*k) := by
  interval_cases k
  · rw [show 8000+40*750 = 38000 from by decide]
    simp only [Row, show 38000+40 = 38040 from by decide, show 38000/2 = 19000 from by decide, show 38000/3 = 12666 from by decide, show 38000/4 = 9500 from by decide, show 38000/5 = 7600 from by decide, show 38000/6 = 6333 from by decide, show 38000/7 = 5428 from by decide, show 38000/8 = 4750 from by decide, show 38000/9 = 4222 from by decide, show 38000/10 = 3800 from by decide]
    exact comparison_38000
  · rw [show 8000+40*751 = 38040 from by decide]
    simp only [Row, show 38040+40 = 38080 from by decide, show 38040/2 = 19020 from by decide, show 38040/3 = 12680 from by decide, show 38040/4 = 9510 from by decide, show 38040/5 = 7608 from by decide, show 38040/6 = 6340 from by decide, show 38040/7 = 5434 from by decide, show 38040/8 = 4755 from by decide, show 38040/9 = 4226 from by decide, show 38040/10 = 3804 from by decide]
    exact comparison_38040
  · rw [show 8000+40*752 = 38080 from by decide]
    simp only [Row, show 38080+40 = 38120 from by decide, show 38080/2 = 19040 from by decide, show 38080/3 = 12693 from by decide, show 38080/4 = 9520 from by decide, show 38080/5 = 7616 from by decide, show 38080/6 = 6346 from by decide, show 38080/7 = 5440 from by decide, show 38080/8 = 4760 from by decide, show 38080/9 = 4231 from by decide, show 38080/10 = 3808 from by decide]
    exact comparison_38080
  · rw [show 8000+40*753 = 38120 from by decide]
    simp only [Row, show 38120+40 = 38160 from by decide, show 38120/2 = 19060 from by decide, show 38120/3 = 12706 from by decide, show 38120/4 = 9530 from by decide, show 38120/5 = 7624 from by decide, show 38120/6 = 6353 from by decide, show 38120/7 = 5445 from by decide, show 38120/8 = 4765 from by decide, show 38120/9 = 4235 from by decide, show 38120/10 = 3812 from by decide]
    exact comparison_38120
  · rw [show 8000+40*754 = 38160 from by decide]
    simp only [Row, show 38160+40 = 38200 from by decide, show 38160/2 = 19080 from by decide, show 38160/3 = 12720 from by decide, show 38160/4 = 9540 from by decide, show 38160/5 = 7632 from by decide, show 38160/6 = 6360 from by decide, show 38160/7 = 5451 from by decide, show 38160/8 = 4770 from by decide, show 38160/9 = 4240 from by decide, show 38160/10 = 3816 from by decide]
    exact comparison_38160
  · rw [show 8000+40*755 = 38200 from by decide]
    simp only [Row, show 38200+40 = 38240 from by decide, show 38200/2 = 19100 from by decide, show 38200/3 = 12733 from by decide, show 38200/4 = 9550 from by decide, show 38200/5 = 7640 from by decide, show 38200/6 = 6366 from by decide, show 38200/7 = 5457 from by decide, show 38200/8 = 4775 from by decide, show 38200/9 = 4244 from by decide, show 38200/10 = 3820 from by decide]
    exact comparison_38200
  · rw [show 8000+40*756 = 38240 from by decide]
    simp only [Row, show 38240+40 = 38280 from by decide, show 38240/2 = 19120 from by decide, show 38240/3 = 12746 from by decide, show 38240/4 = 9560 from by decide, show 38240/5 = 7648 from by decide, show 38240/6 = 6373 from by decide, show 38240/7 = 5462 from by decide, show 38240/8 = 4780 from by decide, show 38240/9 = 4248 from by decide, show 38240/10 = 3824 from by decide]
    exact comparison_38240
  · rw [show 8000+40*757 = 38280 from by decide]
    simp only [Row, show 38280+40 = 38320 from by decide, show 38280/2 = 19140 from by decide, show 38280/3 = 12760 from by decide, show 38280/4 = 9570 from by decide, show 38280/5 = 7656 from by decide, show 38280/6 = 6380 from by decide, show 38280/7 = 5468 from by decide, show 38280/8 = 4785 from by decide, show 38280/9 = 4253 from by decide, show 38280/10 = 3828 from by decide]
    exact comparison_38280
  · rw [show 8000+40*758 = 38320 from by decide]
    simp only [Row, show 38320+40 = 38360 from by decide, show 38320/2 = 19160 from by decide, show 38320/3 = 12773 from by decide, show 38320/4 = 9580 from by decide, show 38320/5 = 7664 from by decide, show 38320/6 = 6386 from by decide, show 38320/7 = 5474 from by decide, show 38320/8 = 4790 from by decide, show 38320/9 = 4257 from by decide, show 38320/10 = 3832 from by decide]
    exact comparison_38320
  · rw [show 8000+40*759 = 38360 from by decide]
    simp only [Row, show 38360+40 = 38400 from by decide, show 38360/2 = 19180 from by decide, show 38360/3 = 12786 from by decide, show 38360/4 = 9590 from by decide, show 38360/5 = 7672 from by decide, show 38360/6 = 6393 from by decide, show 38360/7 = 5480 from by decide, show 38360/8 = 4795 from by decide, show 38360/9 = 4262 from by decide, show 38360/10 = 3836 from by decide]
    exact comparison_38360
  · rw [show 8000+40*760 = 38400 from by decide]
    simp only [Row, show 38400+40 = 38440 from by decide, show 38400/2 = 19200 from by decide, show 38400/3 = 12800 from by decide, show 38400/4 = 9600 from by decide, show 38400/5 = 7680 from by decide, show 38400/6 = 6400 from by decide, show 38400/7 = 5485 from by decide, show 38400/8 = 4800 from by decide, show 38400/9 = 4266 from by decide, show 38400/10 = 3840 from by decide]
    exact comparison_38400
  · rw [show 8000+40*761 = 38440 from by decide]
    simp only [Row, show 38440+40 = 38480 from by decide, show 38440/2 = 19220 from by decide, show 38440/3 = 12813 from by decide, show 38440/4 = 9610 from by decide, show 38440/5 = 7688 from by decide, show 38440/6 = 6406 from by decide, show 38440/7 = 5491 from by decide, show 38440/8 = 4805 from by decide, show 38440/9 = 4271 from by decide, show 38440/10 = 3844 from by decide]
    exact comparison_38440
  · rw [show 8000+40*762 = 38480 from by decide]
    simp only [Row, show 38480+40 = 38520 from by decide, show 38480/2 = 19240 from by decide, show 38480/3 = 12826 from by decide, show 38480/4 = 9620 from by decide, show 38480/5 = 7696 from by decide, show 38480/6 = 6413 from by decide, show 38480/7 = 5497 from by decide, show 38480/8 = 4810 from by decide, show 38480/9 = 4275 from by decide, show 38480/10 = 3848 from by decide]
    exact comparison_38480
  · rw [show 8000+40*763 = 38520 from by decide]
    simp only [Row, show 38520+40 = 38560 from by decide, show 38520/2 = 19260 from by decide, show 38520/3 = 12840 from by decide, show 38520/4 = 9630 from by decide, show 38520/5 = 7704 from by decide, show 38520/6 = 6420 from by decide, show 38520/7 = 5502 from by decide, show 38520/8 = 4815 from by decide, show 38520/9 = 4280 from by decide, show 38520/10 = 3852 from by decide]
    exact comparison_38520
  · rw [show 8000+40*764 = 38560 from by decide]
    simp only [Row, show 38560+40 = 38600 from by decide, show 38560/2 = 19280 from by decide, show 38560/3 = 12853 from by decide, show 38560/4 = 9640 from by decide, show 38560/5 = 7712 from by decide, show 38560/6 = 6426 from by decide, show 38560/7 = 5508 from by decide, show 38560/8 = 4820 from by decide, show 38560/9 = 4284 from by decide, show 38560/10 = 3856 from by decide]
    exact comparison_38560
  · rw [show 8000+40*765 = 38600 from by decide]
    simp only [Row, show 38600+40 = 38640 from by decide, show 38600/2 = 19300 from by decide, show 38600/3 = 12866 from by decide, show 38600/4 = 9650 from by decide, show 38600/5 = 7720 from by decide, show 38600/6 = 6433 from by decide, show 38600/7 = 5514 from by decide, show 38600/8 = 4825 from by decide, show 38600/9 = 4288 from by decide, show 38600/10 = 3860 from by decide]
    exact comparison_38600
  · rw [show 8000+40*766 = 38640 from by decide]
    simp only [Row, show 38640+40 = 38680 from by decide, show 38640/2 = 19320 from by decide, show 38640/3 = 12880 from by decide, show 38640/4 = 9660 from by decide, show 38640/5 = 7728 from by decide, show 38640/6 = 6440 from by decide, show 38640/7 = 5520 from by decide, show 38640/8 = 4830 from by decide, show 38640/9 = 4293 from by decide, show 38640/10 = 3864 from by decide]
    exact comparison_38640
  · rw [show 8000+40*767 = 38680 from by decide]
    simp only [Row, show 38680+40 = 38720 from by decide, show 38680/2 = 19340 from by decide, show 38680/3 = 12893 from by decide, show 38680/4 = 9670 from by decide, show 38680/5 = 7736 from by decide, show 38680/6 = 6446 from by decide, show 38680/7 = 5525 from by decide, show 38680/8 = 4835 from by decide, show 38680/9 = 4297 from by decide, show 38680/10 = 3868 from by decide]
    exact comparison_38680
  · rw [show 8000+40*768 = 38720 from by decide]
    simp only [Row, show 38720+40 = 38760 from by decide, show 38720/2 = 19360 from by decide, show 38720/3 = 12906 from by decide, show 38720/4 = 9680 from by decide, show 38720/5 = 7744 from by decide, show 38720/6 = 6453 from by decide, show 38720/7 = 5531 from by decide, show 38720/8 = 4840 from by decide, show 38720/9 = 4302 from by decide, show 38720/10 = 3872 from by decide]
    exact comparison_38720
  · rw [show 8000+40*769 = 38760 from by decide]
    simp only [Row, show 38760+40 = 38800 from by decide, show 38760/2 = 19380 from by decide, show 38760/3 = 12920 from by decide, show 38760/4 = 9690 from by decide, show 38760/5 = 7752 from by decide, show 38760/6 = 6460 from by decide, show 38760/7 = 5537 from by decide, show 38760/8 = 4845 from by decide, show 38760/9 = 4306 from by decide, show 38760/10 = 3876 from by decide]
    exact comparison_38760
  · rw [show 8000+40*770 = 38800 from by decide]
    simp only [Row, show 38800+40 = 38840 from by decide, show 38800/2 = 19400 from by decide, show 38800/3 = 12933 from by decide, show 38800/4 = 9700 from by decide, show 38800/5 = 7760 from by decide, show 38800/6 = 6466 from by decide, show 38800/7 = 5542 from by decide, show 38800/8 = 4850 from by decide, show 38800/9 = 4311 from by decide, show 38800/10 = 3880 from by decide]
    exact comparison_38800
  · rw [show 8000+40*771 = 38840 from by decide]
    simp only [Row, show 38840+40 = 38880 from by decide, show 38840/2 = 19420 from by decide, show 38840/3 = 12946 from by decide, show 38840/4 = 9710 from by decide, show 38840/5 = 7768 from by decide, show 38840/6 = 6473 from by decide, show 38840/7 = 5548 from by decide, show 38840/8 = 4855 from by decide, show 38840/9 = 4315 from by decide, show 38840/10 = 3884 from by decide]
    exact comparison_38840
  · rw [show 8000+40*772 = 38880 from by decide]
    simp only [Row, show 38880+40 = 38920 from by decide, show 38880/2 = 19440 from by decide, show 38880/3 = 12960 from by decide, show 38880/4 = 9720 from by decide, show 38880/5 = 7776 from by decide, show 38880/6 = 6480 from by decide, show 38880/7 = 5554 from by decide, show 38880/8 = 4860 from by decide, show 38880/9 = 4320 from by decide, show 38880/10 = 3888 from by decide]
    exact comparison_38880
  · rw [show 8000+40*773 = 38920 from by decide]
    simp only [Row, show 38920+40 = 38960 from by decide, show 38920/2 = 19460 from by decide, show 38920/3 = 12973 from by decide, show 38920/4 = 9730 from by decide, show 38920/5 = 7784 from by decide, show 38920/6 = 6486 from by decide, show 38920/7 = 5560 from by decide, show 38920/8 = 4865 from by decide, show 38920/9 = 4324 from by decide, show 38920/10 = 3892 from by decide]
    exact comparison_38920
  · rw [show 8000+40*774 = 38960 from by decide]
    simp only [Row, show 38960+40 = 39000 from by decide, show 38960/2 = 19480 from by decide, show 38960/3 = 12986 from by decide, show 38960/4 = 9740 from by decide, show 38960/5 = 7792 from by decide, show 38960/6 = 6493 from by decide, show 38960/7 = 5565 from by decide, show 38960/8 = 4870 from by decide, show 38960/9 = 4328 from by decide, show 38960/10 = 3896 from by decide]
    exact comparison_38960
  · rw [show 8000+40*775 = 39000 from by decide]
    simp only [Row, show 39000+40 = 39040 from by decide, show 39000/2 = 19500 from by decide, show 39000/3 = 13000 from by decide, show 39000/4 = 9750 from by decide, show 39000/5 = 7800 from by decide, show 39000/6 = 6500 from by decide, show 39000/7 = 5571 from by decide, show 39000/8 = 4875 from by decide, show 39000/9 = 4333 from by decide, show 39000/10 = 3900 from by decide]
    exact comparison_39000
  · rw [show 8000+40*776 = 39040 from by decide]
    simp only [Row, show 39040+40 = 39080 from by decide, show 39040/2 = 19520 from by decide, show 39040/3 = 13013 from by decide, show 39040/4 = 9760 from by decide, show 39040/5 = 7808 from by decide, show 39040/6 = 6506 from by decide, show 39040/7 = 5577 from by decide, show 39040/8 = 4880 from by decide, show 39040/9 = 4337 from by decide, show 39040/10 = 3904 from by decide]
    exact comparison_39040
  · rw [show 8000+40*777 = 39080 from by decide]
    simp only [Row, show 39080+40 = 39120 from by decide, show 39080/2 = 19540 from by decide, show 39080/3 = 13026 from by decide, show 39080/4 = 9770 from by decide, show 39080/5 = 7816 from by decide, show 39080/6 = 6513 from by decide, show 39080/7 = 5582 from by decide, show 39080/8 = 4885 from by decide, show 39080/9 = 4342 from by decide, show 39080/10 = 3908 from by decide]
    exact comparison_39080
  · rw [show 8000+40*778 = 39120 from by decide]
    simp only [Row, show 39120+40 = 39160 from by decide, show 39120/2 = 19560 from by decide, show 39120/3 = 13040 from by decide, show 39120/4 = 9780 from by decide, show 39120/5 = 7824 from by decide, show 39120/6 = 6520 from by decide, show 39120/7 = 5588 from by decide, show 39120/8 = 4890 from by decide, show 39120/9 = 4346 from by decide, show 39120/10 = 3912 from by decide]
    exact comparison_39120
  · rw [show 8000+40*779 = 39160 from by decide]
    simp only [Row, show 39160+40 = 39200 from by decide, show 39160/2 = 19580 from by decide, show 39160/3 = 13053 from by decide, show 39160/4 = 9790 from by decide, show 39160/5 = 7832 from by decide, show 39160/6 = 6526 from by decide, show 39160/7 = 5594 from by decide, show 39160/8 = 4895 from by decide, show 39160/9 = 4351 from by decide, show 39160/10 = 3916 from by decide]
    exact comparison_39160
  · rw [show 8000+40*780 = 39200 from by decide]
    simp only [Row, show 39200+40 = 39240 from by decide, show 39200/2 = 19600 from by decide, show 39200/3 = 13066 from by decide, show 39200/4 = 9800 from by decide, show 39200/5 = 7840 from by decide, show 39200/6 = 6533 from by decide, show 39200/7 = 5600 from by decide, show 39200/8 = 4900 from by decide, show 39200/9 = 4355 from by decide, show 39200/10 = 3920 from by decide]
    exact comparison_39200
  · rw [show 8000+40*781 = 39240 from by decide]
    simp only [Row, show 39240+40 = 39280 from by decide, show 39240/2 = 19620 from by decide, show 39240/3 = 13080 from by decide, show 39240/4 = 9810 from by decide, show 39240/5 = 7848 from by decide, show 39240/6 = 6540 from by decide, show 39240/7 = 5605 from by decide, show 39240/8 = 4905 from by decide, show 39240/9 = 4360 from by decide, show 39240/10 = 3924 from by decide]
    exact comparison_39240
  · rw [show 8000+40*782 = 39280 from by decide]
    simp only [Row, show 39280+40 = 39320 from by decide, show 39280/2 = 19640 from by decide, show 39280/3 = 13093 from by decide, show 39280/4 = 9820 from by decide, show 39280/5 = 7856 from by decide, show 39280/6 = 6546 from by decide, show 39280/7 = 5611 from by decide, show 39280/8 = 4910 from by decide, show 39280/9 = 4364 from by decide, show 39280/10 = 3928 from by decide]
    exact comparison_39280
  · rw [show 8000+40*783 = 39320 from by decide]
    simp only [Row, show 39320+40 = 39360 from by decide, show 39320/2 = 19660 from by decide, show 39320/3 = 13106 from by decide, show 39320/4 = 9830 from by decide, show 39320/5 = 7864 from by decide, show 39320/6 = 6553 from by decide, show 39320/7 = 5617 from by decide, show 39320/8 = 4915 from by decide, show 39320/9 = 4368 from by decide, show 39320/10 = 3932 from by decide]
    exact comparison_39320
  · rw [show 8000+40*784 = 39360 from by decide]
    simp only [Row, show 39360+40 = 39400 from by decide, show 39360/2 = 19680 from by decide, show 39360/3 = 13120 from by decide, show 39360/4 = 9840 from by decide, show 39360/5 = 7872 from by decide, show 39360/6 = 6560 from by decide, show 39360/7 = 5622 from by decide, show 39360/8 = 4920 from by decide, show 39360/9 = 4373 from by decide, show 39360/10 = 3936 from by decide]
    exact comparison_39360
  · rw [show 8000+40*785 = 39400 from by decide]
    simp only [Row, show 39400+40 = 39440 from by decide, show 39400/2 = 19700 from by decide, show 39400/3 = 13133 from by decide, show 39400/4 = 9850 from by decide, show 39400/5 = 7880 from by decide, show 39400/6 = 6566 from by decide, show 39400/7 = 5628 from by decide, show 39400/8 = 4925 from by decide, show 39400/9 = 4377 from by decide, show 39400/10 = 3940 from by decide]
    exact comparison_39400
  · rw [show 8000+40*786 = 39440 from by decide]
    simp only [Row, show 39440+40 = 39480 from by decide, show 39440/2 = 19720 from by decide, show 39440/3 = 13146 from by decide, show 39440/4 = 9860 from by decide, show 39440/5 = 7888 from by decide, show 39440/6 = 6573 from by decide, show 39440/7 = 5634 from by decide, show 39440/8 = 4930 from by decide, show 39440/9 = 4382 from by decide, show 39440/10 = 3944 from by decide]
    exact comparison_39440
  · rw [show 8000+40*787 = 39480 from by decide]
    simp only [Row, show 39480+40 = 39520 from by decide, show 39480/2 = 19740 from by decide, show 39480/3 = 13160 from by decide, show 39480/4 = 9870 from by decide, show 39480/5 = 7896 from by decide, show 39480/6 = 6580 from by decide, show 39480/7 = 5640 from by decide, show 39480/8 = 4935 from by decide, show 39480/9 = 4386 from by decide, show 39480/10 = 3948 from by decide]
    exact comparison_39480
  · rw [show 8000+40*788 = 39520 from by decide]
    simp only [Row, show 39520+40 = 39560 from by decide, show 39520/2 = 19760 from by decide, show 39520/3 = 13173 from by decide, show 39520/4 = 9880 from by decide, show 39520/5 = 7904 from by decide, show 39520/6 = 6586 from by decide, show 39520/7 = 5645 from by decide, show 39520/8 = 4940 from by decide, show 39520/9 = 4391 from by decide, show 39520/10 = 3952 from by decide]
    exact comparison_39520
  · rw [show 8000+40*789 = 39560 from by decide]
    simp only [Row, show 39560+40 = 39600 from by decide, show 39560/2 = 19780 from by decide, show 39560/3 = 13186 from by decide, show 39560/4 = 9890 from by decide, show 39560/5 = 7912 from by decide, show 39560/6 = 6593 from by decide, show 39560/7 = 5651 from by decide, show 39560/8 = 4945 from by decide, show 39560/9 = 4395 from by decide, show 39560/10 = 3956 from by decide]
    exact comparison_39560
  · rw [show 8000+40*790 = 39600 from by decide]
    simp only [Row, show 39600+40 = 39640 from by decide, show 39600/2 = 19800 from by decide, show 39600/3 = 13200 from by decide, show 39600/4 = 9900 from by decide, show 39600/5 = 7920 from by decide, show 39600/6 = 6600 from by decide, show 39600/7 = 5657 from by decide, show 39600/8 = 4950 from by decide, show 39600/9 = 4400 from by decide, show 39600/10 = 3960 from by decide]
    exact comparison_39600
  · rw [show 8000+40*791 = 39640 from by decide]
    simp only [Row, show 39640+40 = 39680 from by decide, show 39640/2 = 19820 from by decide, show 39640/3 = 13213 from by decide, show 39640/4 = 9910 from by decide, show 39640/5 = 7928 from by decide, show 39640/6 = 6606 from by decide, show 39640/7 = 5662 from by decide, show 39640/8 = 4955 from by decide, show 39640/9 = 4404 from by decide, show 39640/10 = 3964 from by decide]
    exact comparison_39640
  · rw [show 8000+40*792 = 39680 from by decide]
    simp only [Row, show 39680+40 = 39720 from by decide, show 39680/2 = 19840 from by decide, show 39680/3 = 13226 from by decide, show 39680/4 = 9920 from by decide, show 39680/5 = 7936 from by decide, show 39680/6 = 6613 from by decide, show 39680/7 = 5668 from by decide, show 39680/8 = 4960 from by decide, show 39680/9 = 4408 from by decide, show 39680/10 = 3968 from by decide]
    exact comparison_39680
  · rw [show 8000+40*793 = 39720 from by decide]
    simp only [Row, show 39720+40 = 39760 from by decide, show 39720/2 = 19860 from by decide, show 39720/3 = 13240 from by decide, show 39720/4 = 9930 from by decide, show 39720/5 = 7944 from by decide, show 39720/6 = 6620 from by decide, show 39720/7 = 5674 from by decide, show 39720/8 = 4965 from by decide, show 39720/9 = 4413 from by decide, show 39720/10 = 3972 from by decide]
    exact comparison_39720
  · rw [show 8000+40*794 = 39760 from by decide]
    simp only [Row, show 39760+40 = 39800 from by decide, show 39760/2 = 19880 from by decide, show 39760/3 = 13253 from by decide, show 39760/4 = 9940 from by decide, show 39760/5 = 7952 from by decide, show 39760/6 = 6626 from by decide, show 39760/7 = 5680 from by decide, show 39760/8 = 4970 from by decide, show 39760/9 = 4417 from by decide, show 39760/10 = 3976 from by decide]
    exact comparison_39760
  · rw [show 8000+40*795 = 39800 from by decide]
    simp only [Row, show 39800+40 = 39840 from by decide, show 39800/2 = 19900 from by decide, show 39800/3 = 13266 from by decide, show 39800/4 = 9950 from by decide, show 39800/5 = 7960 from by decide, show 39800/6 = 6633 from by decide, show 39800/7 = 5685 from by decide, show 39800/8 = 4975 from by decide, show 39800/9 = 4422 from by decide, show 39800/10 = 3980 from by decide]
    exact comparison_39800
  · rw [show 8000+40*796 = 39840 from by decide]
    simp only [Row, show 39840+40 = 39880 from by decide, show 39840/2 = 19920 from by decide, show 39840/3 = 13280 from by decide, show 39840/4 = 9960 from by decide, show 39840/5 = 7968 from by decide, show 39840/6 = 6640 from by decide, show 39840/7 = 5691 from by decide, show 39840/8 = 4980 from by decide, show 39840/9 = 4426 from by decide, show 39840/10 = 3984 from by decide]
    exact comparison_39840
  · rw [show 8000+40*797 = 39880 from by decide]
    simp only [Row, show 39880+40 = 39920 from by decide, show 39880/2 = 19940 from by decide, show 39880/3 = 13293 from by decide, show 39880/4 = 9970 from by decide, show 39880/5 = 7976 from by decide, show 39880/6 = 6646 from by decide, show 39880/7 = 5697 from by decide, show 39880/8 = 4985 from by decide, show 39880/9 = 4431 from by decide, show 39880/10 = 3988 from by decide]
    exact comparison_39880
  · rw [show 8000+40*798 = 39920 from by decide]
    simp only [Row, show 39920+40 = 39960 from by decide, show 39920/2 = 19960 from by decide, show 39920/3 = 13306 from by decide, show 39920/4 = 9980 from by decide, show 39920/5 = 7984 from by decide, show 39920/6 = 6653 from by decide, show 39920/7 = 5702 from by decide, show 39920/8 = 4990 from by decide, show 39920/9 = 4435 from by decide, show 39920/10 = 3992 from by decide]
    exact comparison_39920
  · rw [show 8000+40*799 = 39960 from by decide]
    simp only [Row, show 39960+40 = 40000 from by decide, show 39960/2 = 19980 from by decide, show 39960/3 = 13320 from by decide, show 39960/4 = 9990 from by decide, show 39960/5 = 7992 from by decide, show 39960/6 = 6660 from by decide, show 39960/7 = 5708 from by decide, show 39960/8 = 4995 from by decide, show 39960/9 = 4440 from by decide, show 39960/10 = 3996 from by decide]
    exact comparison_39960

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
