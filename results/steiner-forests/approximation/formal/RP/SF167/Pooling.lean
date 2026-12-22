import RP.SF167.Bids
/-! Original simultaneous batch rule. Unpurchased words can be removed
from a receipt; all real supports and masks remain, including overlap. -/
namespace R67.Bid
noncomputable section
open Finset Submodule
open scoped Classical

variable {V E D I : Type} [Fintype D] [DecidableEq E] [DecidableEq I]
  {g : Net V E D} {P : Finset E} (x : I → Bid E D)

def pool (x : I → Bid E D) (A : Finset I) : Bid E D :=
  ⟨A.biUnion (fun i => (x i).buy),A.biUnion (fun i => (x i).masks),A.biUnion (fun i => (x i).claim)⟩

theorem pool_certified (A : Finset I) (hx : ∀ i ∈ A, certified g P (x i))
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ k ∈ (x j).claim, ¬(x i).seen k) :
    certified g P (pool x A) := by
  induction A using Finset.induction_on with
  | empty =>
    constructor
    · simp [pool]
    · intro w hw _
      simpa [pool,Submodule.mem_bot] using hw
  | @insert i A hi ih =>
    have hx' := fun j (h : j ∈ A) => hx j (mem_insert_of_mem h)
    have ha := ih hx' (fun j hj k hk => sep j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have he : pool x (insert i A) = (x i).together (pool x A) := by
      simp [pool,together]
    rw [he]
    apply joint (hx i (mem_insert_self _ _)) ha
    intro k hk
    obtain ⟨j,hj,hjk⟩ := mem_biUnion.mp hk
    exact sep i (mem_insert_self _ _) j (mem_insert_of_mem hj)
      (fun h => hi (h.symm ▸ hj)) k hjk

omit [DecidableEq I] in
theorem pool_bound (A : Finset I) (g : Net V E D) :
    g.bill (pool x A).buy ≤ ∑ i ∈ A, g.bill (x i).buy := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [pool]
  | @insert i A hi ih =>
    rw [sum_insert hi]
    change g.bill ((insert i A).biUnion (fun i => (x i).buy)) ≤ _
    rw [biUnion_insert]
    exact (g.union_le _ _).trans (add_le_add_right ih _)

def safe (A : Finset I) (i : I) :=
  (x i).claim.filter fun σ => ∀ j ∈ A, j ≠ i → ¬(x j).seen σ

def secure (A : Finset I) := pool (fun i => (x i).narrow (safe x A i)) A

theorem secure_buy (A : Finset I) : (secure x A).buy = (pool x A).buy := rfl

omit [DecidableEq E] in
theorem safe_subset (A : Finset I) (i : I) : safe x A i ⊆ (x i).claim := filter_subset _ _

theorem secured (A : Finset I) (hx : ∀ i ∈ A, certified g P (x i)) :
    certified g P (secure x A) := by
  apply pool_certified
  · exact fun i hi => reduce (hx i hi) (safe_subset x A i)
  · intro i hi j _ hn k hk
    exact (mem_filter.mp hk).2 i hi hn

omit [DecidableEq E] in
theorem safe_disjoint (A : Finset I) (hx : ∀ i ∈ A, certified g P (x i))
    (hn : ∀ i ∈ A, (0:Mask D) ∉ (x i).claim) :
    (↑A : Set I).PairwiseDisjoint (safe x A) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro k hk hl
  have h0 : k ≠ 0 := fun eq => hn _ hi (eq ▸ (mem_filter.mp hk).1)
  exact (mem_filter.mp hl).2 i hi hne (noticed (hx i hi) (mem_filter.mp hk).1 h0)

theorem safe_total (A : Finset I) (hx : ∀ i ∈ A, certified g P (x i))
    (hn : ∀ i ∈ A, (0:Mask D) ∉ (x i).claim) (w : Mask D → ℚ) :
    ∑ j ∈ (secure x A).claim, w j = ∑ i ∈ A, ∑ j ∈ safe x A i, w j :=
  sum_biUnion (safe_disjoint x A hx hn)

def collision (y : Mask D → ℚ) (i j : I) : ℚ :=
  if j=i then 0 else ∑ σ ∈ (x i).claim, if (x j).seen σ then y σ else 0

omit [DecidableEq E] in
theorem cancellation (A : Finset I) {w y : Mask D → ℚ}
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ y j) (i : I) :
    ∑ σ ∈ (x i).claim, w σ ≤
       (∑ σ ∈ safe x A i, w σ) + ∑ j ∈ A, collision x y i j := by
  let f (σ : Mask D) (j : I) := if j=i then (0:ℚ) else if (x j).seen σ then y σ else 0
  have h1 (j : I) : collision x y i j = ∑ σ ∈ (x i).claim, f σ j := by
    unfold collision f
    by_cases he : j=i
    · simp [he]
    · simp [he]
  simp only [h1,safe,sum_filter]
  rw [sum_comm (s:=A),← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  have h2 : ∀ j ∈ A, 0 ≤ f σ j := by
    intro j _
    unfold f
    split_ifs <;> first | exact le_rfl | exact (hw _).1.trans (hw _).2
  split
  next => exact le_add_of_nonneg_right (sum_nonneg h2)
  next h =>
    push Not at h
    obtain ⟨j,hj,hne,hseen⟩ := h
    rw [zero_add]
    apply (hw σ).2.trans
    exact (show y σ = f σ j by simp [f,hne,hseen]).trans_le (single_le_sum h2 hj)
end
end R67.Bid
