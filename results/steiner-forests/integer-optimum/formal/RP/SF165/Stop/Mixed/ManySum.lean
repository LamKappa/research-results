import RP.SF165.Stop.Mixed.Resources
import RP.SF165.Stop.Mixed.ManyPrice

/-! Uniform large-row comparison, keeping the untimely one-owner
deposit on the right side only until it has been used. -/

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


omit tune in
theorem held_bound :
    (kept g P F h T o).card ≤ nc g P F o :=
  (card_filter_le ..).trans (card_filter_le ..)

theorem fewer (a : Season.Scene g P F h Y T) (ho : o ∈ book g T)
    (hk : ¬ a.known (letter g o)) :
    (kept g P F h T o).card < nc g P F o :=
  lt_of_le_of_lt (card_filter_le ..) (Brief.indistinct a ho hk).2.1

variable [DecidableEq D]

omit [DecidableEq D] in
theorem scheduled {n : ℕ} (plan : Rails.Schedule a p n) :
    (output a L s₀ z plan) o =
    base g P F h s₀ z (letter g o) o - Ledger.Role.truePrice a L (letter g o) (z (letter g o)) + outside a s₀ z plan o +
      receipts a z o + buffer a o + 10*Cfg.σ := by
  rw [output,ledger,outside,add_assoc
    (base g P F h s₀ z (letter g o) o - Ledger.Role.truePrice a L (letter g o) (z (letter g o)))]

variable [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem balance_upper (o : Occ V E) :
    (∑ J ∈ kept g P F h T o, (adj a z J - fund a z o J)) ≤ ((kept g P F h T o).card:ℚ)*Cfg.K := by
  have he (J) (_ : J ∈ kept g P F h T o) :
      adj a z J - fund a z o J ≤ Cfg.K :=
    (sub_le_self _ (fund_nn R o J)).trans (adjust_cap R J)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum he

variable {n : ℕ} (plan : Rails.Schedule a p n)

theorem posted (ho : o ∈ book g T)
    (hn : a.normal o.1 o.2) :
    totalDue a p z o ≤ Cfg.a + (∑ J ∈ kept g P F h T o, (adj a z J - fund a z o J)) + receipts a z o := by
  have hs : kept g P F h T o ⊆ owners g P F (letter g o) := fun _ hj => (at_low.mp hj).1
  rw [totalDue,cost,ite_eq_left hn,net_identity ho,sum_sub_distrib]
  linarith only [main_le R ho,funds_subset R ho _ hs]

theorem live_charge (ho : o ∈ book g T) (hm : mixed g P F (letter g o)) :
    totalDue a p z o ≤ Rate.extraCost (s₀ (letter g o)) + outside a s₀ z plan o +
      (∑ J ∈ kept g P F h T o, (adj a z J - fund a z o J)) + receipts a z o := by
  unfold Rate.extraCost
  by_cases hn : a.normal o.1 o.2
  · have hh := le_max_right Cfg.doc (Cfg.a-(Cfg.b - Cfg.o) * (s₀ (letter g o)))
    linarith only [hh,posted R (p:=p) ho hn,regular_fee R plan ho hn]
  have hh := le_max_left Cfg.doc (Cfg.a-(Cfg.b - Cfg.o) * (s₀ (letter g o)))
  have he : 0 ≤ ∑ J, deposit a z o J := sum_nonneg fun _ _ => deposit_nn R ho _
  linarith only [hh,irregular R (p:=p) ho hm hn,outside_nn R plan ho,he]

theorem wide_enough (ho : o ∈ book g T) (hc : 3 ≤ nc g P F o)
    (hw : 4 ≤ weight g F o) : totalDue a p z o ≤ (output a L s₀ z plan) o := by
  have hm : mixed g P F (letter g o) := (by decide : 1 < 3).trans_le hc
  obtain ⟨hu,hv⟩ := many_quote R ho hc hw
  have hσ : 0 ≤ Cfg.σ := by decide +kernel
  have hk₀ : 0 ≤ Cfg.K := by decide +kernel
  rw [scheduled]
  by_cases hk : a.known (letter g o)
  · rw [bill_known hm hk]
    have hb := (balance_upper R o).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℚ) |>.mpr (held_bound (g:=g) (P:=P) (F:=F) (o:=o))) hk₀)
    linarith only [hu,hσ,live_charge R plan ho hm,hb,buffer_nn a o]
  rw [bill_unknown hm hk]
  have hl : ((kept g P F h T o).card:ℚ)+1 ≤ (nc g P F o:ℚ) := by
    exact_mod_cast fewer a ho hk
  have hb := (balance_upper R o).trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr hl) hk₀)
  have hn : ¬a.normal o.1 o.2 := (Brief.indistinct a ho hk).1
  have he : 0 ≤ ∑ J, deposit a z o J := sum_nonneg fun _ _ => deposit_nn R ho _
  linarith only [hv,hσ,hb,irregular R (p:=p) ho hm hn,he,buffer_nn a o,outside_nn R plan ho]

end
end R65.Stop.Mixed
