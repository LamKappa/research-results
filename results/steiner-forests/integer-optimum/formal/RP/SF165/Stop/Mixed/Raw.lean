import RP.SF165.Stop.Mixed.Billing
import RP.SF165.Stop.Mixed.Types

/-! Conversion of physical crossing counts to the actual price tests. -/

namespace R65.Stop.Mixed
noncomputable section
open Finset R67 R67.Era R67.Era.Season R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (mixed nc splitPart doublePart withinOwners waiting
  stranded realUse θ switchable)
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Crown V}
    {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
    {Q : Partition V}


def leftover (g : Net V E D) (F : Finset E) (o : Occ V E) :=
  if weight g F o = 2 then 0 else ((weight g F o:ℚ)-3)*Rate.C

omit tune [Fintype V] [Fintype D] [DecidableEq E] in
theorem enough_crossings (hw : 4 ≤ weight g F o) :
    1 - Cfg.Q + Cfg.K + Cfg.doc ≤ leftover g F o := by
  rw [leftover,ite_eq_right (by omega : weight g F o ≠ 2)]
  have h : (4:ℚ) ≤ weight g F o := by exact_mod_cast hw
  refine le_trans (by decide +kernel : 1-Cfg.Q+Cfg.K+Cfg.doc ≤ Rate.C) ?_
  exact le_mul_of_one_le_left (by decide +kernel) (by linarith only [h])

theorem leftover_nn (a : Season.Scene g P F h Y T) (ho : o ∈ book g T)
    (hm : mixed g P F (letter g o)) : 0 ≤ leftover g F o := by
  have h := Brief.size_of_owners a ho
  have hi : 2 ≤ nc g P F o := hm
  unfold leftover
  split
  · exact le_rfl
  next hn =>
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast
      (show 3 ≤ weight g F o by omega))) (by decide +kernel)

omit tune in
theorem pair_base (hc : nc g P F o = 2) :
    base g P F h s₀ z (letter g o) o =
      Rate.paired (s₀ (letter g o)) (Pricing.fraction g P h (letter g o)) (fat g F o)
        (z (letter g o)).toBody + leftover g F o := by
  have h : (owners g P F (letter g o)).card = 2 := hc
  by_cases hw : weight g F o = 2
  · simp only [base,weightFee,floor,held,splitPart,doublePart,h,hc,hw,fat,Rate.paired,
      leftover,Nat.cast_ofNat,ite_true,ne_eq,not_true_eq_false,decide_false,
      Bool.false_eq_true,ite_false]
    ring
  have hn : (2:ℕ) ≠ weight g F o := Ne.symm hw
  simp only [base,weightFee,floor,held,splitPart,doublePart,h,hc,hw,hn,fat,Rate.paired,
    leftover,ite_true,ite_false,decide_eq_true hw]
  ring

omit tune in
theorem many_base (hc : 3 ≤ nc g P F o) :
    base g P F h s₀ z (letter g o) o =
    Cfg.w + ((weight g F o:ℚ)-2)*Rate.C - s₀ (letter g o)*(z (letter g o)).v +
      (if nc g P F o = weight g F o then Cfg.r * (z (letter g o)).v/3 else 0) := by
  have h : (owners g P F (letter g o)).card ≠ 2 :=
    show nc g P F o ≠ 2 by omega
  rw [base,weightFee,floor,held,ite_eq_right h,splitPart]
  split <;> ring

variable [DecidableEq D]
omit [DecidableEq D] in
theorem bill_known (hm : mixed g P F (letter g o)) (hk : a.known (letter g o)) :
    Ledger.Role.truePrice a L (letter g o) (z (letter g o)) = (z (letter g o)).K :=
  ite_eq_left ⟨hk,Or.inr hm⟩

omit [DecidableEq D] in
theorem bill_unknown (hm : mixed g P F (letter g o)) (hk : ¬a.known (letter g o)) :
    Ledger.Role.truePrice a L (letter g o) (z (letter g o)) = (z (letter g o)).N := by
  have hp : ¬ Ledger.Role.prior a (letter g o) := by
    rintro ⟨_,hh,_⟩
    exact Brief.no_mix hh hm
  rw [Ledger.Role.truePrice,ite_eq_right (fun h => hk h.1),ite_eq_right hp]

end
end R65.Stop.Mixed
