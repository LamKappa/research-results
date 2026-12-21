import Word3.RankScore
import Mathlib.Tactic.Ring

/-! Integer forms of the one-row averages. Distinct menu indices may encode
the same row. Only positive score contributions require a survival bound. -/

namespace Word3.Rank
open Finset

variable {M A I : Type} [Fintype M] {q g b p d K : ℕ}

def MeanBound (q g b : ℕ) (f : M → ℕ) : Prop :=
  (∑ i, f i) * q ≤ 2 * g * Fintype.card M * b

theorem MeanBound.add {c : ℕ} {f h : M → ℕ} (hf : MeanBound q g b f) (hh : MeanBound q g c h) :
    MeanBound q g (b+c) (fun i => f i + h i) := by
  unfold MeanBound at *
  rw [sum_add_distrib, add_mul, mul_add]
  exact Nat.add_le_add hf hh

theorem MeanBound.sum (s : Finset A) (b : A → ℕ) (f : A → M → ℕ)
    (h : ∀ a ∈ s, MeanBound q g (b a) (f a)) :
    MeanBound q g (∑ a ∈ s, b a) (fun i => ∑ a ∈ s, f a i) := by
  unfold MeanBound at *
  rw [sum_comm, sum_mul, mul_sum]
  exact sum_le_sum h

theorem MeanBound.scale (a : ℕ) {f : M → ℕ} (hf : MeanBound q g b f) :
    MeanBound q g (a * b) (fun i => a * f i) := by
  unfold MeanBound at *
  rw [← mul_sum, mul_assoc]
  exact le_trans (Nat.mul_le_mul_left a hf) (by ring_nf; exact le_rfl)

theorem MeanBound.of_subsets [DecidableEq A] (s : Finset A) (w : A → ℕ)
    (t : M → Finset A) (ht : ∀ i, t i ⊆ s)
    (freq : ∀ r ∈ s, 0 < w r → (univ.filter fun i => r ∈ t i).card * q ≤
      2 * g * Fintype.card M) :
    MeanBound q g (∑ r ∈ s, w r) (fun i => ∑ r ∈ t i, w r) := by
  have h (i : M) : ∑ r ∈ t i, w r = ∑ r ∈ s, if r ∈ t i then w r else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (ht i)]
  unfold MeanBound
  simp_rw [h]
  rw [sum_comm, sum_mul, mul_sum]
  apply sum_le_sum
  intro r hr
  by_cases hw : w r = 0
  · simp [hw]
  rw [← sum_filter, sum_const_nat (m := w r) (fun _ _ => rfl), mul_right_comm]
  exact Nat.mul_le_mul_right _ (freq r hr (Nat.pos_of_ne_zero hw))

abbrev Row (p d : ℕ) := Dig p d →ₗ[ZMod p] ZMod p

variable [hp : Fact p.Prime] {rows : M → Row p d}

/-- The exact hypothesis proved for the polynomial row menu. -/
def Balanced (rows : M → Row p d) (K : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (v : I → Dig p d),
    Fintype.card I ≤ K → LinearIndependent (ZMod p) v →
    ∀ t : I → ZMod p,
      (univ.filter fun m => (rows m : Dig p d → ZMod p) ∘ v = t).card * p ^ Fintype.card I ≤
        2 * Fintype.card M

section Patterns
variable [Fintype I] [DecidableEq I]

theorem Balanced.covers (h : Balanced rows K) {v : I → Dig p d} (hI : Fintype.card I ≤ K)
    (hv : LinearIndependent (ZMod p) v) (patterns : Finset (I → ZMod p))
    (s : Finset M) (hs : ∀ m ∈ s, (rows m : Dig p d → ZMod p) ∘ v ∈ patterns) :
    s.card * p ^ Fintype.card I ≤ 2 * patterns.card * Fintype.card M := by
  classical
  let matchesOf (t : I → ZMod p) :=
    univ.filter fun m => (rows m : Dig p d → ZMod p) ∘ v = t
  have hsub : s ⊆ patterns.biUnion matchesOf := fun m hm =>
    mem_biUnion.mpr ⟨_,hs m hm,mem_filter.mpr ⟨mem_univ m,rfl⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le))
  rw [sum_mul]
  calc
    _ ≤ ∑ _ ∈ patterns, 2 * Fintype.card M := sum_le_sum fun t _ => h I v hI hv t
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl)]; ring

theorem Balanced.parametric (h : Balanced rows K) {v : I → Dig p d}
    (hI : Fintype.card I ≤ K) (hv : LinearIndependent (ZMod p) v)
    (shape : ZMod p → I → ZMod p) (s : Finset M)
    (hs : ∀ m ∈ s, ∃ a, (rows m : Dig p d → ZMod p) ∘ v = shape a) :
    s.card * p ^ Fintype.card I ≤ 2 * p * Fintype.card M := by
  have hpatt : (univ.image shape).card ≤ p :=
    card_image_le.trans (by rw [card_univ, ZMod.card])
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpatt))
  apply h.covers hI hv
  intro m hm
  obtain ⟨a,ha⟩ := hs m hm
  exact mem_image.mpr ⟨a,mem_univ _,ha.symm⟩

theorem Balanced.zeros (h : Balanced rows K) {v : I → Dig p d} (hI : Fintype.card I ≤ K)
    (hv : LinearIndependent (ZMod p) v) (s : Finset M)
    (hs : ∀ m ∈ s, ∀ i, rows m (v i) = 0) :
    s.card * p ^ Fintype.card I ≤ 2 * 1 * Fintype.card M := by
  rw [mul_one]
  apply le_trans _ (h I v hI hv 0)
  exact Nat.mul_le_mul_right _ (card_le_card fun m hm =>
    mem_filter.mpr ⟨mem_univ _,funext (hs m hm)⟩)

end Patterns

theorem Balanced.one (h : Balanced rows K) (hK : 1 ≤ K) {w : Dig p d} (hw : w ≠ 0)
    (s : Finset M) (hs : ∀ m ∈ s, rows m w = 0) :
    s.card * p ≤ 2 * 1 * Fintype.card M := by
  let v : Fin 1 → Dig p d := fun _ => w
  have hv : LinearIndependent (ZMod p) v := linearIndependent_unique_iff.mpr hw
  simpa using h.zeros (by simpa using hK) hv s (fun m hm _ => hs m hm)

def retained (s : Finset A) (w : A → Dig p d) (r : Row p d) :=
  s.filter fun a => r (w a) = 0

/-- Covers all collision and all valid or invalid correction records.
The nonzero residual hypothesis is required record by record. -/
theorem mean_retained (h : Balanced rows K) (hK : 1 ≤ K)
    (s : Finset A) (w : A → Dig p d) (cost : A → ℕ) (hw : ∀ a ∈ s, w a ≠ 0) :
    MeanBound p 1 (∑ a ∈ s, cost a)
      (fun m => ∑ a ∈ retained s w (rows m), cost a) := by
  classical
  apply MeanBound.of_subsets _ _ _ (fun _ => filter_subset _ _)
  intro a ha _
  exact h.one hK (hw a ha) _ (fun _ hm => (mem_filter.mp (mem_filter.mp hm).2).2)

end Word3.Rank
