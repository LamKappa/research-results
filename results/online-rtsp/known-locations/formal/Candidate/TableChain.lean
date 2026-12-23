import Candidate.BudgetC2

namespace OnlineRTSP.Pricing

theorem chain_cons {x : Nat} {v : Region} {vs : List Region}
    (hv : verified v = true) (eq : x = v.lo) (h : chain (upper v) vs = true) :
    chain x (v::vs) = true := by simp [chain,eq,hv,h]

def tables : List Region :=
  [dataA0,
   dataT01,
   dataT02,
   dataT03,
   dataT04,
   dataT05,
   dataT06,
   dataT07,
   dataA1,
   dataT09,
   dataT10,
   dataT11,
   dataT12,
   dataA2,
   dataT14,
   dataT15,
   dataT16,
   dataT17,
   dataB0,
   dataT19,
   dataT20,
   dataT21,
   dataT22,
   dataT23,
   dataT24,
   dataT25,
   dataT26,
   dataB1,
   dataT28,
   dataT29,
   dataT30,
   dataT31,
   dataT32,
   dataT33,
   dataB2,
   dataT35,
   dataT36,
   dataT37,
   dataT38,
   dataT39,
   dataC0,
   dataT41,
   dataT42,
   dataT43,
   dataT44,
   dataT45,
   dataT46,
   dataC1,
   dataT48,
   dataT49,
   dataT50,
   dataT51,
   dataT52,
   dataC2]

set_option maxRecDepth 8192 in
theorem all_tables : chain 0 tables = true := by
  unfold tables
  apply chain_cons verifiedA0 (by rfl)
  apply chain_cons verifiedT01 (by rfl)
  apply chain_cons verifiedT02 (by rfl)
  apply chain_cons verifiedT03 (by rfl)
  apply chain_cons verifiedT04 (by rfl)
  apply chain_cons verifiedT05 (by rfl)
  apply chain_cons verifiedT06 (by rfl)
  apply chain_cons verifiedT07 (by rfl)
  apply chain_cons verifiedA1 (by rfl)
  apply chain_cons verifiedT09 (by rfl)
  apply chain_cons verifiedT10 (by rfl)
  apply chain_cons verifiedT11 (by rfl)
  apply chain_cons verifiedT12 (by rfl)
  apply chain_cons verifiedA2 (by rfl)
  apply chain_cons verifiedT14 (by rfl)
  apply chain_cons verifiedT15 (by rfl)
  apply chain_cons verifiedT16 (by rfl)
  apply chain_cons verifiedT17 (by rfl)
  apply chain_cons verifiedB0 (by rfl)
  apply chain_cons verifiedT19 (by rfl)
  apply chain_cons verifiedT20 (by rfl)
  apply chain_cons verifiedT21 (by rfl)
  apply chain_cons verifiedT22 (by rfl)
  apply chain_cons verifiedT23 (by rfl)
  apply chain_cons verifiedT24 (by rfl)
  apply chain_cons verifiedT25 (by rfl)
  apply chain_cons verifiedT26 (by rfl)
  apply chain_cons verifiedB1 (by rfl)
  apply chain_cons verifiedT28 (by rfl)
  apply chain_cons verifiedT29 (by rfl)
  apply chain_cons verifiedT30 (by rfl)
  apply chain_cons verifiedT31 (by rfl)
  apply chain_cons verifiedT32 (by rfl)
  apply chain_cons verifiedT33 (by rfl)
  apply chain_cons verifiedB2 (by rfl)
  apply chain_cons verifiedT35 (by rfl)
  apply chain_cons verifiedT36 (by rfl)
  apply chain_cons verifiedT37 (by rfl)
  apply chain_cons verifiedT38 (by rfl)
  apply chain_cons verifiedT39 (by rfl)
  apply chain_cons verifiedC0 (by rfl)
  apply chain_cons verifiedT41 (by rfl)
  apply chain_cons verifiedT42 (by rfl)
  apply chain_cons verifiedT43 (by rfl)
  apply chain_cons verifiedT44 (by rfl)
  apply chain_cons verifiedT45 (by rfl)
  apply chain_cons verifiedT46 (by rfl)
  apply chain_cons verifiedC1 (by rfl)
  apply chain_cons verifiedT48 (by rfl)
  apply chain_cons verifiedT49 (by rfl)
  apply chain_cons verifiedT50 (by rfl)
  apply chain_cons verifiedT51 (by rfl)
  apply chain_cons verifiedT52 (by rfl)
  apply chain_cons verifiedC2 (by rfl)
  rfl

end OnlineRTSP.Pricing
