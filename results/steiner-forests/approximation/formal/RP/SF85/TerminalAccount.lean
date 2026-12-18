import RP.SF85.TwoMoves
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


def targetLoss (J : Finset V) := (1+offset g P h (finalMask g P F T J))*(v.program J).c
def quotaNow (J : Finset V) (r : Era V E) :=
  2*(v.program J).c-(occurrences g P F r J (finalMask g P F T J):ℚ)*v.targetLoss J
def payTwo (J : Finset V) := v.twoMove J (v.program J)

theorem target_nonnegative (he : ever g P F T J 2) : 0 ≤ v.targetLoss J :=
  mul_nonneg (add_nonneg zero_le_one (offset_ok a (a.visible (a.root_final he))).1) (Rates.cpos _)

theorem quota_at_most (he : ever g P F T J 2) (r : Era V E) :
    v.quotaNow J r ≤ 2*(v.program J).c :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (v.target_nonnegative he))

omit [DecidableEq D] [Fintype E] in
theorem matched_total (a : Scene g P F h Y T) (he : ever g P F T J 2) :
    let i := finalMask g P F T J
    (∑ r ∈ lifetime g P F T J,(occurrences g P F r J i:ℚ)*r.len) = g.publicTime P h i := by
  intro i
  have h₀ : owners g P F i={J} := a.final_owner he
  have hi : i ∈ g.labels P h := a.visible (a.root_final he)
  let f (j : Mask D) : ℚ := if j=i then 1 else 0
  have hx : ∀ r ∈ T,∀ U ∈ g.active r.old,J ∉ owners g P F (word g U) → f (word g U)=0 := by
    intro _ _ _ _ h
    exact ite_eq_right fun e => h (by rw [e,h₀];exact mem_singleton_self _)
  have hh := (all_columns g P F J (fun _ => f) hx).trans (label_bill a.clock f)
  simp only [f,credits,ite_mul,one_mul,zero_mul,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  change (∑ r ∈ lifetime g P F T J,(occurrences g P F r J i:ℚ)*r.len)=_
  have hf : (g.labels P h).filter (fun j => j=i)={i} := by
    simp [filter_eq',hi]
  rw [hf,sum_singleton] at hh
  exact hh

theorem quota_whole (he : ever g P F T J 2) :
    0 ≤ ∑ r ∈ lifetime g P F T J,v.quotaNow J r*r.len := by
  let i := finalMask g P F T J
  have h₀ : (1+offset g P h i)*g.publicTime P h i ≤ 2*age g P F T J :=
    (decays a (a.visible (a.root_final he))).trans_eq (by rw [a.active_last he])
  have eq (r : Era V E) : v.quotaNow J r*r.len =
      2*(v.program J).c*r.len - v.targetLoss J*((occurrences g P F r J i:ℚ)*r.len) := by
    unfold quotaNow i;ring
  simp_rw [eq]
  rw [sum_sub_distrib,←mul_sum,←mul_sum,matched_total a he,sub_nonneg]
  change (1+offset g P h i)*(v.program J).c*g.publicTime P h i ≤
    2*(v.program J).c*age g P F T J
  linarith only [mul_le_mul_of_nonneg_right h₀ (Rates.cpos (v.program J))]

theorem finished (he : ever g P F T J 2)
    (hb : ∀ r ∈ T,J ∈ working g P F r → v.quotaNow J r ≤ v.byDay J (v.payTwo J) r) :
    0 ≤ v.entire J := by
  refine (v.quota_whole he).trans (le_trans ?_ (v.daily_sum (v.two_fair he (v.program J))))
  exact sum_le_sum fun _ hr => mul_le_mul_of_nonneg_right
    (hb _ (mem_filter.mp hr).1 (working_iff.mpr (mem_filter.mp hr).2)) (Era.pos _).le

end Board
end Scene
end Season
end Era
end
end R85
