import RP.SF167.Damage
namespace R67.Era.Season
noncomputable section
open Finset Clusters
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] {L : X → ℚ} {s : ℚ}
variable [tune : Precision] {l : Shift}


def lengthOf (n : ℕ) := Sweep.visits*(n+1)
def quotaFor (n : ℕ) := lengthOf n ^ (lengthOf n+1)

omit tune in
theorem enough (n : ℕ) : 10 ≤ lengthOf n :=
  (show 10 ≤ Sweep.visits by unfold Sweep.visits periods;decide).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem secondary (n : ℕ) (hn : baseRank=lengthOf n) : (n:ℚ)*tiny ≤ ε := by
  rw [tiny,one_div,←div_eq_mul_inv,div_le_iff₀ positive_base,hn,lengthOf,Nat.cast_mul,
    ←mul_assoc,mul_comm ε,Sweep.sweep_mass,one_mul]
  exact_mod_cast Nat.le_succ n

theorem initial_fits {n : ℕ} (h : threshold rounds ≤ n) : limit ≤ quotaFor n := by
  have he : baseRank ≤ lengthOf n :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0<2 by decide))).trans
    ((h.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ Sweep.positive))
  exact (Nat.pow_le_pow_left he _).trans (Nat.pow_le_pow_right
    (base_pos.trans_le he) (Nat.add_le_add_right he 1))

omit tune in
theorem rescale {R : X → X → Prop} (hr : Thin univ R) (hs : 0<s)
    (hl : ∀ x,0 ≤ L x) (hq : ∀ x,0<L x → s ≤ L x) (n : ℕ) :
    ∃ f,Tags univ (quotaFor n) f ∧ ∃ e : X → ℚ,(∀ x,0≤e x) ∧
      (∀ x y,R x y → f x≠f y → min (L x) (L y) ≤ e x ∨ min (L x) (L y) ≤ e y) ∧
      (n:ℚ)*(∑ x,e x) ≤ 6*ε*∑ x,L x := by
  let tune' : Precision := ⟨lengthOf n, enough n⟩
  have hn : @baseRank tune' = lengthOf n := rfl
  obtain ⟨f,hf,e,he,hg,ht⟩ := global_debit (tune:=tune') hr hs hl hq
  have hi : limit=quotaFor n := by unfold quotaFor limit widePeriods;rw [hn]
  refine ⟨f,hi ▸ hf,e,he,hg,?_⟩
  calc
    _ ≤ (n:ℚ)*(6*tiny* ∑ x,L x) := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
    _ = 6*((n:ℚ)*tiny)*(∑ x,L x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (secondary n hn)
      (by norm_num)) (sum_nonneg fun x _ => hl x)
end
end R67.Era.Season
