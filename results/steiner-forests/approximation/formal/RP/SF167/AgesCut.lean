import RP.SF167.ByClass
import RP.SF167.PhysicalMiss
namespace R67.Era.Season
noncomputable section
open Finset Clusters
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] {L : X → ℚ} {s : ℚ}
variable [tune : Precision] {l : Shift}


def brokenTotal (L : X → ℚ) (s : ℚ) (l : Shift) :=
  ∑ x,if broken s l (L x) then L x else 0

omit [DecidableEq X] in
theorem few_breaks (hl : ∀ x,0 ≤ L x) (s : ℚ) :
    ∃ l,brokenTotal L s l ≤ tiny * ∑ x,L x := by
  let _ : Nonempty Shift := ⟨⟨0,base_pos⟩⟩
  obtain ⟨l,_,hm⟩ := exists_min_image univ (brokenTotal L s) univ_nonempty
  have he := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,card_univ,show (Fintype.card Shift:ℚ)=baseRank by simp [Shift]] at he
  refine ⟨l,?_⟩
  rw [tiny,one_div,inv_mul_eq_div,le_div_iff₀' positive_base]
  refine he.trans ?_
  unfold brokenTotal
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (hl x) (by exact_mod_cast one_break s (L x))

def generation (s : ℚ) (l : Shift) (x : ℚ) : Option ℕ :=
  if s ≤ x then some (band s l x) else none

omit [Fintype X] [DecidableEq X] in
theorem generation_close (hs : 0 < s) (hl : ∀ x,0 ≤ L x) (hq : ∀ x,0<L x → s ≤ L x)
    {x y : X} (he : generation s l (L x) = generation s l (L y)) :
    L x ≤ side^widePeriods*L y := by
  by_cases hx : 0<L x
  · have hx' := hq x hx
    rw [generation,ite_eq_left hx',generation] at he
    split at he
    next hy => exact band_equal hs hx' hy (Option.some.inj he)
    contradiction
  exact (le_of_not_gt hx).trans (mul_nonneg (pow_nonneg side_pos.le _) (hl y))

theorem divide_labels {R : X → X → Prop} (hr : Thin univ R) (hs : 0<s)
    (hl : ∀ x,0 ≤ L x) (hq : ∀ x,0<L x → s ≤ L x) (l : Shift) :
    ∃ B,∃ f,Tags univ limit f ∧
      (∀ x y,R x y → generation s l (L x)=generation s l (L y) →
        x ∉ B → y ∉ B → f x=f y) ∧
      ∑ x ∈ B,L x ≤ 4*tiny*∑ x,L x := by
  obtain ⟨B,_,f,hf,he,hb⟩ := hr.cut (l:=fun x => generation s l (L x))
    (Nat.pow_pos base_pos) tiny_pos.le bound_scale.ge (fun x _ => hl x)
      (fun _ _ _ _ => generation_close hs hl hq)
  exact ⟨B,f,hf,fun x y => he x (mem_univ _) y (mem_univ _),hb⟩
end
end R67.Era.Season
