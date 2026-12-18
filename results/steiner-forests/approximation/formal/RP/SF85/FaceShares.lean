import RP.SF85.Asking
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
open Rates (b₀ χ)
variable (w : Family a) (hr : r ∈ T) (hu : U ∈ g.active r.old)

include hr hu


theorem piece_nn : 0 ≤ v.piece w r U :=
  add_nonneg (v.fund_nn hr hu _) (v.right_nn w hr hu)

theorem earn_gain {e : ℚ} (he : e ≤ v.entitled w v.rule (word g U)) :
    Rates.gain (s₀ (word g U)) e ≤ v.piece w r U := by
  have ht := v.given_nn w v.rule (word g U)
  have h₀ := max_le ht (le_trans (sub_le_self e (show 0 ≤ χ by decide +kernel)) he)
  exact (mul_le_mul_of_nonneg_right h₀ (v.prices _ (appears_public a.clock hr hu)).1).trans
    (le_add_of_nonneg_left (v.fund_nn hr hu _))

theorem if_paid (hn : a.normal r U) (hs : v.faithful (word g U)) :
    v.entitled w v.rule (word g U) = b₀+w.bonus (word g U) := by
  unfold faithful at hs
  rw [entitled,v.normal_share hr hu hn,ite_eq_left hs]

theorem if_ordinary (hn : a.normal r U) :
    b₀-Rates.ω+w.bonus (word g U) ≤ v.entitled w v.rule (word g U) := by
  rw [entitled,v.normal_share hr hu hn]
  refine add_le_add ?_ le_rfl
  split
  · exact sub_le_self _ Rates.ωpos.le
  exact le_rfl

omit [DecidableEq D] [Fintype E] in
theorem relative (hd : (owners g P F (word g U)).card=2) (hk : a.known (word g U)) :
    ratioPay g P F h T r (word g U) ≤ w.bonus (word g U) :=
  a.pair_amount hd hr hu hk w (by simp [flag])

theorem pass_no_base (hd : (owners g P F (word g U)).card=2)
    (hh : a.known (word g U) ∨ g.width F (Net.tag U)=2) :
    Rates.gain (s₀ (word g U)) (ratioPay g P F h T r (word g U)) ≤ v.piece w r U := by
  by_cases hk : a.known (word g U)
  · exact v.earn_gain w hr hu ((relative w hr hu hd hk).trans
      (le_add_of_nonneg_left (v.base_nn ..)))
  have ht := v.unpaid v.only_anchors hr hu ⟨hd,hh.resolve_left hk,hk⟩
  exact (v.side_payment (appears_public a.clock hr hu) _ _).trans
    (ht.trans (le_add_of_nonneg_right (v.right_nn w hr hu)))

theorem pass_regular (hd : (owners g P F (word g U)).card=2) (hn : a.normal r U)
    (hs : v.faithful (word g U)) :
    Rates.gain (s₀ (word g U)) (ratioPay g P F h T r (word g U)+b₀) ≤ v.piece w r U := by
  apply v.earn_gain w hr hu
  rw [v.if_paid w hr hu hn hs,add_comm b₀]
  exact add_le_add (relative w hr hu hd (a.ordinary_group hr hu hn).1) le_rfl

theorem pass_shrunk (hd : (owners g P F (word g U)).card=2) (hn : a.normal r U) :
    Rates.gain (s₀ (word g U)) (ratioPay g P F h T r (word g U)+b₀-Rates.ω) ≤
      v.piece w r U := by
  apply v.earn_gain w hr hu
  refine le_trans ?_ (v.if_ordinary w hr hu hn)
  linarith only [relative w hr hu hd (a.ordinary_group hr hu hn).1]

theorem full_gain (hn : a.normal r U) (hs : v.faithful (word g U)) :
    Rates.gain (s₀ (word g U)) b₀ ≤ v.piece w r U := by
  apply v.earn_gain w hr hu
  rw [v.if_paid w hr hu hn hs]
  exact le_add_of_nonneg_right (w.bonus_nn _)

theorem basic_gain (hn : a.normal r U) :
    Rates.gain (s₀ (word g U)) (b₀-Rates.ω) ≤ v.piece w r U :=
  v.earn_gain w hr hu (v.common w hr hu hn)

end Board
end Scene
end Season
end Era
end
end R85
