import RP.SF165.Stop.Mixed.Types
import RP.SF165.Stop.Mixed.Floor

/-! A retained two-seat owner is always timely. Its final mask is a
proper submask of each mixed position at which it has two seats.
The time correction is bounded by the *current* row fraction. -/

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


theorem carried (a : Season.Scene g P F h Y T)
    (ho : o ∈ book g T) (hj : J ∈ kept g P F h T o) :
    ∀ d, finalMask g P F T J d ≠ 0 → letter g o d ≠ 0 :=
  fun _ hd => terminal_present a.clock (at_book.mp ho).1 (at_book.mp ho).2
    (at_low.mp hj).1 (at_low.mp hj).2.1 hd

theorem first_hit (a : Season.Scene g P F h Y T)
    (ho : o ∈ book g T) (hj : J ∈ kept g P F h T o) :
    timely g P F T a.cap J (letter g o) := Brief.owner_timely a ho (at_low.mp hj).2.1

theorem proper (a : Season.Scene g P F h Y T) (hm : mixed g P F (letter g o))
    (hj : J ∈ kept g P F h T o) : finalMask g P F T J ≠ letter g o := by
  intro he
  have hu := last_private (Rebate.last a.clock (at_low.mp hj).2.2)
  rw [he] at hu
  exact Brief.no_mix hu hm

theorem linked (a : Season.Scene g P F h Y T)
    (ho : o ∈ book g T) (hm : mixed g P F (letter g o)) (hj : J ∈ kept g P F h T o) :
    sizable g P h Cfg.δ (letter g o) (finalMask g P F T J) := by
  have hh := (at_low.mp hj).2.2
  refine ⟨⟨proper a hm hj,fun _ hd =>
    mem_filter.mpr ⟨mem_univ _,carried a ho hj _ (mem_filter.mp hd).2⟩⟩,?_⟩
  rw [Brief.same_lifetime a (classical_hold hh)]
  exact hh.2

theorem low_ordinary (a : Season.Scene g P F h Y T)
    (ho : o ∈ book g T) (hm : mixed g P F (letter g o)) (hj : J ∈ kept g P F h T o)
    (hp : Pricing.priority g P h (letter g o) = true) :
    Pricing.priority g P h (finalMask g P F T J) = false := by
  have hs := Rebate.last a.clock (at_low.mp hj).2.2
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have hl := last_posted a.clock hs
  obtain ⟨d,hd⟩ := last_named hs
  apply Bool.eq_false_iff.mpr
  intro hu
  have he := Net.exclusive a.history hi hl ((Pricing.preferred a.history hi).mp hp)
    ((Pricing.preferred a.history hl).mp hu) (carried a ho hj d hd) hd
  exact proper a hm hj he.symm

theorem time_cap (a : Season.Scene g P F h Y T)
    (ho : o ∈ book g T) (hm : mixed g P F (letter g o)) (hj : J ∈ kept g P F h T o) :
    Brief.θ g P F h T J ≤ Pricing.fraction g P h (letter g o) := by
  have hh := (at_low.mp hj).2.2
  have ht := Brief.theta_range a (classical_hold hh)
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  by_cases hp : Pricing.priority g P h (letter g o) = true
  · let H := finalMask g P F T J
    have h₀ := low_ordinary a ho hm hj hp
    obtain ⟨d,hd⟩ := last_named (Rebate.last a.clock hh)
    have hu := carried a ho hj d hd
    have hl := last_posted a.clock (Rebate.last a.clock hh)
    have hy := Net.exposure_iff.mpr hi
    have hb : g.publicTime P h (letter g o) + g.publicTime P h H ≤ 2*age g P F T J := by
      have hz : {letter g o,H} ⊆ g.mentions P h d :=
        insert_subset (mem_filter.mpr ⟨hi,hu⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hl,hd⟩))
      have hv := sum_le_sum_of_subset_of_nonneg (f:=g.publicTime P h) hz (fun _ _ _ => g.public_nn ..)
      rw [sum_pair (proper a hm hj).symm,Net.all_visits a.history,Brief.equiv_age a hd] at hv
      exact hv
    have hw := Net.after_user (g:=g) (P:=P) (h:=h) hu
    rw [Brief.equiv_age a hd] at hw
    refine le_min ht.2 ?_
    have hx : 0 < 2*age g P F T J-g.publicTime P h H := by linarith only [hy,hb]
    have he : Brief.θ g P F h T J =
        g.publicTime P h H/(2*age g P F T J-g.publicTime P h H) := by simp [Brief.θ,h₀,H]
    rw [he,le_sub_iff_add_le,le_div_iff₀ hy]
    have hc := mul_le_mul_of_nonneg_left (show g.publicTime P h (letter g o) ≤
        2*age g P F T J-g.publicTime P h H by linarith only [hb]) ht.1.le
    rw [he,div_mul_cancel₀ _ hx.ne'] at hc
    linarith only [hc,hw,hb]
  rw [(Pricing.exposure_fraction a.history hi).2.2 (Bool.eq_false_iff.mpr hp)]
  exact ht.2

end
end R65.Stop.Mixed
