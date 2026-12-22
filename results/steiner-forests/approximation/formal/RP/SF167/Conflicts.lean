import RP.SF167.Invoices
/-! The one-sided replacement may conflict with surviving single and mixed
invoices. Delete conflicting claims, not their already purchased materials.
The entire overlap is covered by one lifetime per chosen coordinate. -/
namespace R67
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {D R : Type} [Fintype D] [DecidableEq D] [DecidableEq R]
def fiber (A : Finset R) (w : R → Mask D) (j : Mask D) := A.filter (fun i => w i=j)

def untouched (S : Finset (Mask D)) (key : Mask D → D) (v : Mask D) : Prop :=
  ∀ j ∈ S, v (key j) = 0

def spare (A : Finset R) (w : R → Mask D) (S : Finset (Mask D)) (key : Mask D → D) :=
  A.filter fun i => untouched S key (w i)

def offKey (A : Finset R) (w : R → Mask D) (y : R → ℚ)
    (key : Mask D → D) (j : Mask D) :=
  ∑ i ∈ A.filter (fun i => w i (key j) ≠ 0 ∧ w i ≠ j), y i

omit [Fintype D] [DecidableEq D] [DecidableEq R] in
theorem spare_subset {A : Finset R} {w : R → Mask D} {S : Finset (Mask D)} {k : Mask D → D} :
    spare A w S k ⊆ A := filter_subset _ _

omit [DecidableEq D] [DecidableEq R] in
theorem fiber_off (A : Finset R) (w : R → Mask D) (y : R → ℚ)
    (key : Mask D → D) {j : Mask D} (hn : j (key j) ≠ 0) :
    offKey A w y key j + ∑ i ∈ fiber A w j, y i =
      ∑ i ∈ A.filter (fun i => w i (key j) ≠ 0), y i := by
  classical
  let U := A.filter fun i => w i (key j) ≠ 0
  have hull := sum_filter_add_sum_filter_not U (fun i => w i = j) y
  have eq : U.filter (fun i => w i = j) = fiber A w j := by
    ext i
    simp only [U,fiber,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.2]; exact hn⟩,h.2⟩⟩
  have eq' : U.filter (fun i => ¬w i = j) =
      A.filter (fun i => w i (key j) ≠ 0 ∧ w i ≠ j) := by
    ext i; simp [U,and_assoc]
  rw [eq,eq',add_comm] at hull
  exact hull

omit [Fintype D] [DecidableEq D] [DecidableEq R] in
/-- An arbitrary subset B of occurrences, each owning at most one unit
of its time. A lost receipt can be charged to any reserved key it uses. -/
theorem lost_uniform {B : Finset R} (w : R → Mask D)
    (S : Finset (Mask D)) (key : Mask D → D)
    (pay : R → ℚ) (hp : ∀ i ∈ B, 0 ≤ pay i) :
    (∑ i ∈ B, pay i) ≤ (∑ i ∈ spare B w S key, pay i) +
      ∑ j ∈ S, ∑ i ∈ B.filter (fun i => w i (key j) ≠ 0), pay i := by
  let f := fun (i : R) (j : Mask D) => if w i (key j) ≠ 0 then pay i else 0
  have hi : (∑ i ∈ B, pay i) ≤
      ∑ i ∈ B, ((if untouched S key (w i) then pay i else 0) + ∑ j ∈ S, f i j) := by
    apply sum_le_sum
    intro i hi
    have hz (j : Mask D) (_ : j ∈ S) : 0 ≤ f i j := by
      unfold f
      split
      · exact hp i hi
      · exact le_rfl
    by_cases h : untouched S key (w i)
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (sum_nonneg hz)
    · rw [ite_eq_right h,zero_add]
      unfold untouched at h
      push Not at h
      obtain ⟨j,hj,hn⟩ := h
      exact (show pay i = f i j by unfold f; rw [ite_eq_left hn]).trans_le (single_le_sum hz hj)
  rw [sum_add_distrib,sum_comm (s:=B) (t:=S)] at hi
  simpa only [spare,sum_filter,f] using hi


def gross (T : Finset R) (w : R → Mask D) (y m : R → ℚ) (j : Mask D) :=
  (∑ i ∈ fiber T w j, m i * y i)/4

omit [DecidableEq D] in
theorem key_charge {A U T : Finset R} (hu : U ⊆ A) (ht : T ⊆ A) (hd : Disjoint U T)
    (w : R → Mask D) (key : Mask D → D) (y m : R → ℚ)
    (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, m i ≤ 2)
    {j : Mask D} (hn : j (key j) ≠ 0) (hs : ∀ i ∈ U, w i ≠ j) :
    (∑ i ∈ U.filter (fun i => w i (key j) ≠ 0), y i) +
      (∑ i ∈ T.filter (fun i => w i (key j) ≠ 0), m i * y i/4) ≤
    offKey A w y key j + gross T w y m j := by
  let B := U.filter fun i => w i (key j) ≠ 0
  let C := T.filter fun i => w i (key j) ≠ 0 ∧ w i ≠ j
  have dis : Disjoint B C := disjoint_left.mpr fun _ h1 h2 =>
    disjoint_left.mp hd (mem_filter.mp h1).1 (mem_filter.mp h2).1
  have sub : B ∪ C ⊆ A.filter (fun i => w i (key j) ≠ 0 ∧ w i ≠ j) := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_filter.mpr ⟨hu (mem_filter.mp h).1,(mem_filter.mp h).2,hs _ (mem_filter.mp h).1⟩
    · exact mem_filter.mpr ⟨ht (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=y) sub
    (fun i hi _ => hy i (mem_filter.mp hi).1)
  rw [sum_union dis] at h1
  have h2 : ∑ i ∈ C, m i * y i / 4 ≤ ∑ i ∈ C, y i := by
    apply sum_le_sum
    intro i hi
    have hx := (mem_filter.mp hi).1
    linarith only [mul_le_mul_of_nonneg_right (hm i hx) (hy _ (ht hx)),hy _ (ht hx)]
  have hh := fiber_off T w (fun i => m i*y i/4) key hn
  unfold offKey at hh ⊢
  rw [← hh]
  unfold gross
  have eq : (∑ i ∈ fiber T w j, m i * y i) / 4 =
      ∑ i ∈ fiber T w j, m i * y i / 4 := by simp only [div_eq_mul_inv,sum_mul]
  rw [eq,← add_assoc]
  exact add_le_add_left (le_trans (add_le_add_right h2 _) h1) _

end
end R67
