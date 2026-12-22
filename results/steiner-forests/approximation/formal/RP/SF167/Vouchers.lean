import RP.SF167.ThirdBill
import RP.SF167.WidePublic
import RP.SF167.Fano

/-! Extra receipts on true labels. The vector x is fixed before any
batch is selected. Each x i j is already multiplied by the length. -/
namespace R67.Net
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype D] [DecidableEq R]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {m : R → ℚ}
    {part : R → Finset E} {lead : Finset V → Mask D}
    {hist : History E} {K : Mask D → Finset R} {l r : Mask D → Mask D}
    {key : Mask D → D} {x : R → Mask D → ℚ}
    {L C : Finset (Mask D)} {i : R} {j z : Mask D}

def checks (A : Finset R) (x : R → Mask D → ℚ) (L : Finset (Mask D)) :=
  L.filter fun j => ∃ i ∈ A, 0 < x i j
def touched (C : Finset (Mask D)) (l r : Mask D → Mask D) (j : Mask D) :=
  l j ∈ C ∨ r j ∈ C
def boostRate (w : R → Mask D) (C : Finset (Mask D)) (l r : Mask D → Mask D)
    (K : Mask D → Finset R) (i : R) : ℚ :=
  if i ∈ K (w i) ∧ touched C l r (w i) then 4 else 4/3

structure Receipts (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (Z : R → Stamp V) (A U T : Finset R) (part : R → Finset E)
    (K : Mask D → Finset R) (l r : Mask D → Mask D)
    (hist : History E) (key : Mask D → D) (x : R → Mask D → ℚ) : Prop where
  nn : ∀ i ∈ A, ∀ j, 0 ≤ x i j
  top : ∀ i ∈ A, ∀ j, x i j ≤ (Z i).len
  direct : ∀ i ∈ A, ∀ j, 0 < x i j →
    j ∈ g.labels P hist ∧ ∃ e ∈ F, g.jump (Z i).cut e ≠ 0 ∧ s e = j
  quiet : ∀ i ∈ U, ∀ j, x i j = 0
  pairs : ∀ j, ∀ i ∈ K j, i ∈ T ∧
    (∀ z ∈ ({l j,r j} : Finset (Mask D)), ∃ e ∈ part i, s e = z) ∧
    (∀ B, ∑ z ∈ B, x i z ≤ (Z i).len) ∧
    ∀ z, 0 < x i z → z = l j ∨ z = r j
  third : ∀ i ∈ T, i ∉ K (g.word Z i) → ∀ j, x i j ≤ 2*(Z i).len/3
  avoid : ∀ j, (K j).Nonempty →
    gross T (g.word Z) (duration Z) (fun _ => 4/3) j <
      (∑ i ∈ K j, (Z i).len) - offKey A (g.word Z) (duration Z) key j →
    ∀ i ∈ A, ∀ z, 0 < x i z → z (key j) ≠ 0 → z = l j ∨ z = r j

namespace Receipts

omit [Fintype D] in
theorem range (w : R → Mask D) (C : Finset (Mask D)) (l r : Mask D → Mask D)
    (K : Mask D → Finset R) (i : R) :
    4/3 ≤ boostRate w C l r K i ∧ boostRate w C l r K i ≤ 4 := by
  unfold boostRate
  split <;> norm_num

omit [DecidableEq R] in
theorem dominates (w : R → Mask D) (y : R → ℚ) (key : Mask D → D) (K : Mask D → Finset R)
    (A U T : Finset R) (hy : ∀ i, 0 ≤ y i)
    (m n : R → ℚ) (hm : ∀ i, m i ≤ n i) (j : Mask D) :
    gross T w y m j ≤ gross T w y n j ∧
    letterPay A U T w y m key K j ≤ letterPay A U T w y n key K j := by
  have hl : gross T w y m j ≤ gross T w y n j :=
    div_le_div_of_nonneg_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (hy i))
      (by norm_num)
  exact ⟨hl,add_le_add le_rfl (max_le_max hl le_rfl)⟩

variable (h : g.GeneralRows P F s Z A U T part m lead K l r)
    (a : g.Receipts P F s Z A U T part K l r hist key x)

include h a in
theorem covered (ht : touched C l r j) :
    (∑ i ∈ K j, (Z i).len) ≤ gross T (g.word Z) (duration Z)
      (boostRate (g.word Z) C l r K) j := by
  let w := g.word Z
  let n := boostRate w C l r K
  have hs : K j ⊆ fiber T w j := by
    intro i hi
    exact mem_filter.mpr ⟨(a.pairs j i hi).1,(mem_filter.mp (h.hit j hi)).2⟩
  have he : (∑ i ∈ K j,n i*duration Z i) = 4*∑ i ∈ K j,(Z i).len := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h₁ : w i = j := (mem_filter.mp (h.hit j hi)).2
    unfold n boostRate
    rw [h₁,ite_eq_left (And.intro hi ht)]
    rfl
  have h₂ := sum_le_sum_of_subset_of_nonneg (f:=fun i => n i*duration Z i) hs
    (fun i _ _ => mul_nonneg (le_trans (by norm_num) (range w C l r K i).1) (Z i).pos.le)
  rw [he] at h₂
  change _ ≤ (∑ i ∈ fiber T w j,n i*duration Z i)/4
  linarith only [h₂]

include h a in
theorem untangled (hi : j ∈ reserveSet A T (g.word Z) (duration Z)
      (boostRate (g.word Z) (checks A x L) l r K) key K L)
    (hz : z ∈ checks A x L) : z (key j) = 0 := by
  let w := g.word Z
  let C := checks A x L
  let n := boostRate w C l r K
  have hv : (K j).Nonempty := reserve_pos h.st (fun i _ => (Z i).pos.le)
    (fun i _ => le_trans (by norm_num) (range w C l r K i).1) hi
  have hh := (mem_filter.mp hi).2
  have hm := (dominates w (duration Z) key K A U T (fun i => (Z i).pos.le)
    _ n (fun i => (range w C l r K i).1) j).1
  obtain ⟨i,hi',he⟩ := (mem_filter.mp hz).2
  by_contra hn
  have hu := a.avoid j hv (hm.trans_lt hh) i hi' z he hn
  have ht : touched C l r j := hu.elim (fun hx => Or.inl (hx ▸ hz)) (fun hx => Or.inr (hx ▸ hz))
  have hh' := covered h a ht
  have hr : 0 ≤ offKey A w (duration Z) key j := sum_nonneg (fun i _ => (Z i).pos.le)
  exact hh.not_ge ((sub_le_self _ hr).trans hh')

end Receipts
end
end R67.Net
