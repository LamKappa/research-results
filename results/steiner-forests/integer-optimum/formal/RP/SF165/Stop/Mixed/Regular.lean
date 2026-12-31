import RP.SF165.Stop.Mixed.Surplus

/-! A requested second-group charge is paid exactly once. The
ordinary charge uses the single longest availability in the previous
bound. -/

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


theorem by_type (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (ho : o ∈ book g T) (hc : nc g P F o = 2) :
    (∑ J ∈ owners g P F (letter g o), blockCharge a z o J) =
      (profile g P F h T o).kept * (profile g P F h T o).per (fat g F o) (z (letter g o)).sendB + (profile g P F h T o).broad * Rate.bonusMax -
      (profile g P F h T o).free*Cfg.d - (∑ J ∈ kept g P F h T o,adj a z J) - (∑ J ∈ seniorAt g P F h T o, Rate.spend (adj a z J)) := by
  have hl : (∑ J ∈ kept g P F h T o,blockCharge a z o J) =
      ∑ J ∈ kept g P F h T o,((profile g P F h T o).per (fat g F o) (z (letter g o)).sendB - adj a z J) :=
    sum_congr rfl fun _ hj => ite_eq_left hj
  have hs : (∑ J ∈ seniorAt g P F h T o,blockCharge a z o J) =
      ∑ J ∈ seniorAt g P F h T o,(Rate.bonusMax - Rate.spend (adj a z J)) :=
    sum_congr rfl fun _ hj => senior_amount hj
  have hf : (∑ J ∈ unheld g P F h T o,blockCharge a z o J) =
      ∑ _ ∈ unheld g P F h T o,(-Cfg.d) :=
    sum_congr rfl fun _ hj => free_amount hj
  rw [sum_cases (P:=P) (F:=F) (h:=h) ho,hl,hs,hf,(counts_valid a ho hc).2]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,profile]
  ring

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem spare_total (ho : o ∈ book g T) (hc : nc g P F o = 2) :
    (∑ J ∈ owners g P F (letter g o),surplus a z o J) + main a z o + nearDue g P F (adj a z) o ≤
    (profile g P F h T o).kept * (profile g P F h T o).per (fat g F o) (z (letter g o)).sendB + (profile g P F h T o).broad * Rate.bonusMax + (profile g P F h T o).promise - (profile g P F h T o).free*Cfg.d +
      receipts a z o + 2*Cfg.σ := by
  have he : (owners g P F (letter g o)).card = 2 := hc
  simp only [surplus,sum_add_distrib,sum_const,nsmul_eq_mul,he,Nat.cast_ofNat]
  rw [by_type a z ho hc,main_pair ho hc,net_identity ho]
  linarith only [funds R ho]

theorem ordinary_pair {n : ℕ} (plan : Rails.Schedule a p n) (ho : o ∈ book g T)
    (hc : nc g P F o = 2) (hn : a.normal o.1 o.2) :
    totalDue a p z o ≤ (output a L s₀ z plan) o := by
  have hk : a.known (letter g o) :=
    (a.ordinary_group (at_book.mp ho).1 (at_book.mp ho).2 hn).1
  have he : (if (profile g P F h T o).forced (Pricing.priority g P h (letter g o)) then Cfg.b3*s₀ (letter g o) else 0) ≤ extra a s₀ plan o := by
    split
    next hf =>
      rw [extra,ite_eq_left (forced hc hf)]
    exact extra_nn R plan ho
  have hp := peak_bound R ho hc hk
  have hu := quote_pay R plan ho hc hk
  rw [ite_eq_left hn,regular] at hu
  rw [totalDue,cost,ite_eq_left hn]
  unfold room at hp
  linarith only [hp,hu,he,spare_total R ho hc,buffer_nn a o,
    show 0 ≤ Cfg.σ by decide +kernel]

end
end R65.Stop.Mixed
