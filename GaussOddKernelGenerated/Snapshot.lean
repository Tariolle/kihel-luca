module
public import GaussOddKernelGenerated.S000
public import GaussOddKernelGenerated.S001
public import GaussOddKernelGenerated.S002
public import GaussOddKernelGenerated.S003
public import GaussOddKernelGenerated.S004
public import GaussOddKernelGenerated.S005
public import GaussOddKernelGenerated.S006
public import GaussOddKernelGenerated.S007
public import GaussOddKernelGenerated.S008
public import GaussOddKernelGenerated.S009
public import GaussOddKernelGenerated.S010
public import GaussOddKernelGenerated.S011
public import GaussOddKernelGenerated.S012
public import GaussOddKernelGenerated.S013
public import GaussOddKernelGenerated.S014
public import GaussOddKernelGenerated.S015
public import GaussOddKernelGenerated.S016
public import GaussOddKernelGenerated.S017
public import GaussOddKernelGenerated.S018
public import GaussOddKernelGenerated.S019
public import GaussOddKernelGenerated.S020
public import GaussOddKernelGenerated.S021
public import GaussOddKernelGenerated.S022
public import GaussOddKernelGenerated.S023
public import GaussOddKernelGenerated.S024
public import GaussOddKernelGenerated.S025
public import GaussOddKernelGenerated.S026
public import GaussOddKernelGenerated.S027
public import GaussOddKernelGenerated.S028
public import GaussOddKernelGenerated.S029
public import GaussOddKernelGenerated.S030
public import GaussOddKernelGenerated.S031
public import GaussOddKernelGenerated.S032
public import GaussOddKernelGenerated.S033
public import GaussOddKernelGenerated.S034
public import GaussOddKernelGenerated.S035
public import GaussOddKernelGenerated.S036
public import GaussOddKernelGenerated.S037
public import GaussOddKernelGenerated.S038
public import GaussOddKernelGenerated.S039
public import GaussOddKernelGenerated.S040
public import GaussOddKernelGenerated.S041
public import GaussOddKernelGenerated.S042
public import GaussOddKernelGenerated.S043

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace GaussOddKernelGenerated

def snapshot (i : Nat) : Nat :=
  let g := i/32
  (((if g/64<22 then (if g/64<11 then (if g/64<5 then (if g/64<2 then (if g/64<1 then S000 (g%64) else S001 (g%64)) else (if g/64<3 then S002 (g%64) else (if g/64<4 then S003 (g%64) else S004 (g%64)))) else (if g/64<8 then (if g/64<6 then S005 (g%64) else (if g/64<7 then S006 (g%64) else S007 (g%64))) else (if g/64<9 then S008 (g%64) else (if g/64<10 then S009 (g%64) else S010 (g%64))))) else (if g/64<16 then (if g/64<13 then (if g/64<12 then S011 (g%64) else S012 (g%64)) else (if g/64<14 then S013 (g%64) else (if g/64<15 then S014 (g%64) else S015 (g%64)))) else (if g/64<19 then (if g/64<17 then S016 (g%64) else (if g/64<18 then S017 (g%64) else S018 (g%64))) else (if g/64<20 then S019 (g%64) else (if g/64<21 then S020 (g%64) else S021 (g%64)))))) else (if g/64<33 then (if g/64<27 then (if g/64<24 then (if g/64<23 then S022 (g%64) else S023 (g%64)) else (if g/64<25 then S024 (g%64) else (if g/64<26 then S025 (g%64) else S026 (g%64)))) else (if g/64<30 then (if g/64<28 then S027 (g%64) else (if g/64<29 then S028 (g%64) else S029 (g%64))) else (if g/64<31 then S030 (g%64) else (if g/64<32 then S031 (g%64) else S032 (g%64))))) else (if g/64<38 then (if g/64<35 then (if g/64<34 then S033 (g%64) else S034 (g%64)) else (if g/64<36 then S035 (g%64) else (if g/64<37 then S036 (g%64) else S037 (g%64)))) else (if g/64<41 then (if g/64<39 then S038 (g%64) else (if g/64<40 then S039 (g%64) else S040 (g%64))) else (if g/64<42 then S041 (g%64) else (if g/64<43 then S042 (g%64) else S043 (g%64)))))))) >>> (520*(i%32))) % (2^520)
def factorialAt : Nat→Nat := KihelGauss.KernelOdd.readAt primes.modulus stride snapshot

end GaussOddKernelGenerated
