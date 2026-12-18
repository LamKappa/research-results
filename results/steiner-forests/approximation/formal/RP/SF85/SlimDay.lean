import RP.SF85.Reassign
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)
variable (hs : v.selected J)
include hs


omit hs in
theorem thin_else (hi : i ∉ smallerRows g P F T J) (r : Era V E) :
    v.thinMove J r i = -(γ*v.outgo (smallerRows g P F T J) i) := by
  rw [thinMove,spread,netAt,ite_eq_right hi,ite_eq_right hi,zero_sub,mul_neg,add_zero]

theorem special_zero (r : Era V E) :
    v.thinMove J r (finalMask g P F T J)=0 := by
  let i := finalMask g P F T J
  have h₀ : v.outgo (smallerRows g P F T J) i=0 := by
    apply sum_eq_zero
    intro j _
    have h₁ := (v.source_bounds j i).1
    have h₂ := (v.source_bounds j i).2
    exact h₁.antisymm' (h₂.trans_eq (v.premium hs).2.1)
  rw [v.thin_else (no_last g P F T J),h₀,mul_zero,neg_zero]

theorem anchor_value (r : Era V E)
    (hi : word g U=finalMask g P F T J) :
    v.gift r U J+v.thinMove J r (word g U) = k := by
  have h₁ := a.final_owner hs.2.1
  rw [v.given_one (show owners g P F (word g U)={J} by rw [hi,h₁]),hi,v.special_zero hs,add_zero,paidPure,
    ite_eq_left (a.root_final hs.2.1),ite_eq_left hs,ite_eq_left rfl]

theorem born_again (h₁ : word g U ∈ smallerRows g P F T J) (r : Era V E) :
    substitute g P h r (word g U)-v.anchorFee J (word g U) ≤
    v.gift r U J+v.thinMove J r (word g U) := by
  obtain ⟨hb,ho⟩ := other_pure a h₁
  have hh := (mem_erase.mp (mem_filter.mp h₁).1).1
  have hc : v.outgo (smallerRows g P F T J) (word g U) ≤ 3*v.charged (word g U) := by
    simpa only [Nat.cast_ofNat] using v.other_bound (N:=3) (others_size a hs.2.1) h₁
  rw [v.given_one ho,paidPure,ite_eq_left hb,ite_eq_left hs,ite_eq_right hh,
    thinMove,spread,netAt,ite_eq_left h₁,ite_eq_left h₁,middle]
  linarith only [mul_le_mul_of_nonneg_left hc Rates.γpos.le]

theorem thin_cost (r : Era V E) (_hu : U ∈ traffic g P F r J) :
    -(γ*v.outgo (smallerRows g P F T J) (word g U)) ≤
    v.gift r U J+v.thinMove J r (word g U) := by
  by_cases h₁ : word g U ∈ smallerRows g P F T J
  · apply le_trans _ (v.born_again hs h₁ r)
    have hh : 0 ≤ v.outgo (smallerRows g P F T J) (word g U) :=
      sum_nonneg fun _ _ => (v.source_bounds _ _).1
    apply le_trans (neg_nonpos.mpr (mul_nonneg Rates.γpos.le hh))
    apply sub_nonneg.mpr
    apply (v.fee_range _ _).2.trans
    exact levels.2.1.trans (by unfold substitute;split;exact le_rfl;exact levels.1)
  rw [v.thin_else h₁]
  exact le_add_of_nonneg_left (v.gift_nn ..)

theorem thin_off (hcap : v.capacity) (hr : r ∈ T) (hn : ¬a.regular r J)
    (ha : assisted g P F T r J) : 0 ≤ v.byDay J (v.thinMove J) r := by
  refine le_trans (by norm_num : (0:ℚ)≤2) (v.too_early hcap hn ha ?_)
  have h₀ := sum_le_sum (s:=traffic g P F r J) (fun _ hu => v.thin_cost hs r hu)
  rw [sum_neg_distrib,←mul_sum] at h₀
  refine le_trans ?_ h₀
  have hx := v.outgo_all hcap ((others_size a hs.2.1).trans (by decide : 4≤5)) hr J
  norm_num [γ]
  linarith only [hx,pad_nn]

end Board
end Scene
end Season
end Era
end
end R85
