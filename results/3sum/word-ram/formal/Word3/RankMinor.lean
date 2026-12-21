import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
Each coordinate *set* is counted once. Its sorted order and the supplied
enumeration of column labels specify a concrete square matrix. Linear independence
appears in the proofs, never as an oracle used to evaluate a rank score.
-/

namespace Word3.Rank
open Finset

abbrev Dig (p d : ℕ) := Fin d → ZMod p
abbrev Frame (d n : ℕ) := {s : Finset (Fin d) // s.card = n}

theorem frame_card (d n : ℕ) : Fintype.card (Frame d n) = d.choose n := by
  rw [Fintype.card_subtype]
  have hs : (univ.filter fun s : Finset (Fin d) => s.card = n) =
      powersetCard n (univ : Finset (Fin d)) := by
    ext s
    simp
  rw [hs, card_powersetCard, card_univ, Fintype.card_fin]

def coord {d n : ℕ} (s : Frame d n) (i : Fin n) : Fin d :=
  s.val.orderEmbOfFin s.property i

theorem coord_mem {d n : ℕ} (s : Frame d n) (i : Fin n) : coord s i ∈ s.val :=
  s.val.orderEmbOfFin_mem s.property i

theorem coord_onto {d n : ℕ} (s : Frame d n) (a : Fin d) (ha : a ∈ s.val) :
    ∃ i, coord s i = a := by
  change a ∈ Set.range (s.val.orderEmbOfFin s.property)
  rwa [range_orderEmbOfFin]

variable {p d n : ℕ} [hp : Fact p.Prime]
variable {I J : Type} [Fintype I] [DecidableEq I]

/-- The enumeration is an argument so no choice of column order is needed. -/
def minor (e : I ≃ Fin n) (v : I → Dig p d) (s : Frame d n) : Matrix I I (ZMod p) :=
  Matrix.of fun i j => v j (coord s (e i))

def minors (e : I ≃ Fin n) (v : I → Dig p d) : ℕ :=
  (univ.filter fun s => (minor e v s).det ≠ 0).card

theorem minors_le (e : I ≃ Fin n) (v : I → Dig p d) : minors e v ≤ d.choose n := by
  unfold minors
  exact (card_filter_le _ _).trans (by rw [card_univ, frame_card])

theorem minors_eq_zero_of_short (e : I ≃ Fin n) (v : I → Dig p d) (h : d < n) :
    minors e v = 0 := Nat.eq_zero_of_le_zero ((minors_le e v).trans (Nat.choose_eq_zero_of_lt h).le)

theorem indep_size [Fintype J] [DecidableEq J] {v : I → J → ZMod p}
    (hv : LinearIndependent (ZMod p) v) : Fintype.card I ≤ Fintype.card J := by
  let f : (I → ZMod p) → J → ZMod p := fun c => ∑ i, c i • v i
  have hf : Function.Injective f := fun c b h =>
    funext (Fintype.linearIndependent_iffₛ.mp hv c b h)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card] at h
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h

theorem indep_of_minor {e : I ≃ Fin n} {v : I → Dig p d} {s : Frame d n}
    (h : (minor e v s).det ≠ 0) : LinearIndependent (ZMod p) v := by
  let L : Dig p d →ₗ[ZMod p] (I → ZMod p) :=
    LinearMap.pi fun i => LinearMap.proj (coord s (e i))
  exact LinearIndependent.of_comp L (Matrix.linearIndependent_cols_of_det_ne_zero h)

omit [DecidableEq I] in
/-- Retaining a spanning set of rows preserves column independence. -/
private theorem restrict_rows {v : I → Dig p d} (hv : LinearIndependent (ZMod p) v)
    {K : Type} (a : K → Fin d) (r : J → Fin d)
    (hs : Submodule.span (ZMod p) (Set.range ((fun u i => v i u) ∘ a)) =
      Submodule.span (ZMod p) (Set.range (fun u i => v i u)))
    (hr : ∀ b, ∃ j, r j = a b) :
    LinearIndependent (ZMod p) (fun i j => v i (r j)) := by
  rw [Fintype.linearIndependent_iff] at *
  intro c hc
  apply hv c
  funext u
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  have hu : (fun i => v i u) ∈ Submodule.span (ZMod p)
      (Set.range ((fun t i => v i t) ∘ a)) := by
    rw [hs]
    exact Submodule.subset_span ⟨u, rfl⟩
  suffices ∀ y ∈ Submodule.span (ZMod p) (Set.range ((fun t i => v i t) ∘ a)),
      ∑ i, c i * y i = 0 from this _ hu
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨j, hj⟩ := hr b
    simpa [Finset.sum_apply, hj] using congrFun hc j
  | zero => simp
  | add x y _ _ h1 h2 => simp [mul_add, sum_add_distrib, h1, h2]
  | smul t x _ h1 =>
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (c _) t, ← mul_sum, h1, mul_zero]

theorem exists_minor_of_indep (e : I ≃ Fin n) {v : I → Dig p d}
    (hv : LinearIndependent (ZMod p) v) : ∃ s, (minor e v s).det ≠ 0 := by
  classical
  obtain ⟨K, a, ha, hs, ha'⟩ := exists_linearIndependent' (ZMod p) (fun u i => v i u)
  let : Fintype K := Fintype.ofInjective a ha
  have hv' := restrict_rows hv a a hs (fun b => ⟨b, rfl⟩)
  have heq : Fintype.card K = Fintype.card I := le_antisymm (indep_size ha') (indep_size hv')
  let s : Frame d n := ⟨univ.image a, by
    rw [card_image_of_injective _ ha, card_univ, heq, Fintype.card_congr e, Fintype.card_fin]⟩
  have hr : ∀ b, ∃ i, coord s (e i) = a b := by
    intro b
    obtain ⟨j, hj⟩ := coord_onto s (a b) (mem_image_of_mem a (mem_univ b))
    exact ⟨e.symm j, by rw [e.apply_symm_apply, hj]⟩
  refine ⟨s, Matrix.nonsingular_iff_det_ne_zero.mp ?_⟩
  exact Matrix.Nonsingular.of_linearIndependent_col
    (restrict_rows hv a (fun i => coord s (e i)) hs hr)

theorem minors_pos_iff (e : I ≃ Fin n) (v : I → Dig p d) :
    0 < minors e v ↔ LinearIndependent (ZMod p) v := by
  rw [minors, card_pos]
  constructor
  · rintro ⟨s, hs⟩
    exact indep_of_minor (mem_filter.mp hs).2
  · intro hv
    obtain ⟨s, hs⟩ := exists_minor_of_indep e hv
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩

end Word3.Rank
