import Word3.OrbitBlock

/-! The four separately rounded p-ary spaces of the actual block. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Orbit
open scoped Classical

abbrev Slice (p n : ℕ) := Fin (Nat.clog p (2^n)) → ZMod p
abbrev HeaderSpace (p k : ℕ) := Slice p (242560*k)
abbrev SourceEnd (p k : ℕ) := Slice p (71104*k)
abbrev DirectEnd (p k : ℕ) := Slice p (143200*k)
abbrev TagSpace (p k : ℕ) := Slice p (39328*k)
abbrev RowEnd (p k : ℕ) := SourceEnd p k × DirectEnd p k
abbrev Groups (k : ℕ) := Fin (192632*k)
abbrev Fixed (p k : ℕ) := Block (Groups k) (TagSpace p k) (HeaderSpace p k)
  (RowEnd p k) (SourceEnd p k) k

variable {p k : ℕ} [Fact p.Prime]

theorem slice_card (hp : 4 < p) (n : ℕ) :
    2^n ≤ Fintype.card (Slice p n) ∧ Fintype.card (Slice p n) ≤ p * 2^n := by
  have h1 : 1 < p := by omega
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  refine ⟨Nat.le_pow_clog h1 _,?_⟩
  by_cases hz : n = 0
  · subst n
    simp
    omega
  have h2 : 1 < (2:ℕ)^n := Nat.one_lt_pow hz (by decide)
  have ht := Nat.pow_pred_clog_lt_self h1 h2
  have he := Nat.clog_pos h1 h2
  calc
    _ = p * p ^ (Nat.clog p (2^n)).pred := by rw [←pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos he).symm
    _ ≤ _ := Nat.mul_le_mul_left _ ht.le

theorem fixed_sizes (hp : 4 < p) (k : ℕ) :
    Sizes p k (TagSpace p k) (HeaderSpace p k) (RowEnd p k) (SourceEnd p k) := by
  obtain ⟨ht,ht'⟩ := slice_card hp (39328*k)
  obtain ⟨hh,hh'⟩ := slice_card hp (242560*k)
  obtain ⟨hb,hb'⟩ := slice_card hp (71104*k)
  obtain ⟨ha,ha'⟩ := slice_card hp (143200*k)
  refine ⟨ht,ht',hh,hh',?_,?_,hb,hb'⟩
  · rw [Fintype.card_prod,show 214304*k = 71104*k+143200*k by ring,pow_add]
    exact Nat.mul_le_mul hb ha
  · rw [Fintype.card_prod,show 214304*k = 71104*k+143200*k by ring,pow_add]
    exact (Nat.mul_le_mul hb' ha').trans_eq (by ring)

/-- Simultaneous existence for every odd prime p > 4 and every
M = 640000 k with k ≥ 512. It uses the same three linear maps, label
layouts and displacement map in every translated copy of the block. -/
theorem fixed_block (hp : 4 < p) (hk : 512 ≤ k) : ∃ b : Fixed p k, Certified p b :=
  choose_block hp hk (Fintype.card_fin _) (fixed_sizes hp k)

end Word3.Orbit
