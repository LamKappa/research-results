import RP.SF165.Rate.LocalCharge.Ordinary
import RP.SF165.Rate.LocalCharge.Eligibility

/-! The absent true complement always uses a multiple crossing. Its
full-row reverse debit is paid exactly once to this occurrence. -/
namespace R65.Rate.LocalCharge
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (otherBasic realUse)
open R67.Guard (clip)
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y : ℚ} {T : Finset (Era V E)} {r : Era V E} {o o' o'' : Occ V E}
    {U U' U'' J : Finset V} {i j k : Mask D} {d : D}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}
    {z : Mask D → Rate.Action} {c : Ledger.Card D} {R : Finset D}
    {A : Finset (Finset V)}


omit tune in
theorem b_single (s : ℚ) (y : Bool) (P : Plan) :
    P.half-P.J-P.lam-ds s P+P.rho ≤ B1 s y P :=
  le_max_right _ _

omit tune in
theorem b_other (y : Bool) (P : Plan) :
    P.half-P.J-P.lam ≤ B2 y P := le_max_right _ _

omit tune in
theorem e_single (s : ℚ) (P : Plan) :
    P.half-P.L-P.z+P.rho ≤ E1 s false P :=
  le_max_right _ _

omit tune in
theorem e_other (P : Plan) :
    P.half-P.L-P.z/2 ≤ E2 false P := le_max_right _ _


namespace Panel
variable (C : Panel a R L s₀ z J c)
include C

theorem pairB (u : Entry a J i o) (v : Entry a J j o')
    (ha : normalAsk a R L s₀ J c i) (hb : openBill a R L J c j)
    (he : i+j=finalMask g P F T J) :
    finalRate a z J ≤ amount a R L s₀ z J c o+amount a R L s₀ z J c o' := by
  have hu : routeB a R L s₀ J c i := ⟨ha,by rw [peer he];exact hb⟩
  have hv : reverseB a R L s₀ J c j := by
    rw [reverseB,peer ((add_comm ..).trans he)]
    exact hu
  have hi := ha.2.2.1
  have hj := hb.2.2.1
  rw [C.root,u.payB hu,v.unrouted hb,ite_eq_left hv]
  by_cases hs : Era.weight g F o=1
  · rw [ite_eq_left hs]
    have ht := C.funds.across _ u.basic _ v.basic he hi hj _ u.atTime _ v.atTime hs
      (v.nontrue hb.2.2.2)
    linarith only [ht,b_single (s₀ i) (earns g P h s₀ z i) (stage a z J)]
  rw [ite_eq_right hs]
  have ht := (C.funds.outer _ u.basic hi _ u.atTime).1
  have hm := (C.funds.outer _ v.basic hj _ v.atTime).1
  linarith only [ht,hm,b_other (earns g P h s₀ z i) (stage a z J)]

theorem cap_wall (v : Entry a J j o')
    (hx : ¬exceptions g P F h T L J j) (hn : ¬c.inside (clip R j))
    (ht : a.edgeLabel j) (hk : kind g P h s₀ j=.capOrd)
    (hm : c.limit (clip R j)) :
    (stage a z J).half+(stage a z J).L+(stage a z J).z/2 ≤ amount a R L s₀ z J c o' := by
  rw [v.capped hx hn ht hk]
  by_cases hs : Era.weight g F o'=1
  · rw [ite_eq_left hs]
    linarith only [C.wall_money v ht hn hm hs]
  rw [ite_eq_right hs]
  linarith only [(C.funds.outer _ v.basic hn _ v.atTime).1]

end Panel

end
end R65.Rate.LocalCharge
