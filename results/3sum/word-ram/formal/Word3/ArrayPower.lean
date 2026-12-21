import Word3.FixedRank

/-! Extraction from the ordered tensor semiring into a fixed scalar
decomposition, with all rows of a tensor power present. -/
noncomputable section
namespace Word3.Decomposition
open OAI.LinearAlgebra.MatrixExponent.Spectral
open scoped Classical

variable {F I Y : Type} [Field F] [Fintype I] [Nonempty I] [Fintype Y]

def block (f : (I → Y) → F) (k : ℕ) (x : I → Fin k → Y) : F :=
  ∏ t, f fun i => x i t

theorem change_index {Z : Type} [Fintype Z] (f : (I → Y) → F) (g : (I → Z) → F)
    (e : Y ≃ Z) (he : ∀ x, f x = g (fun i => e (x i))) :
    Tensor.array f = Tensor.array g := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => e) ?_
  intro x
  exact (Raw.coeff_ofTable _ f x).trans
    ((he x).trans (Raw.coeff_ofTable _ g _).symm)

theorem block_power (f : (I → Y) → F) (k : ℕ) :
    Tensor.array (block f k) = Tensor.array f ^ k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Tensor.ofRaw_eq
    refine Raw.equiv_coeff (fun _ => Equiv.ofUnique (Fin 0 → Y) Unit) ?_
    intro x
    refine (Raw.coeff_ofTable _ (block f 0) x).trans ?_
    change block f 0 x = ∑ _ : Unit, ∏ _ : I, (1:F)
    simp [block]
  | succ k ih =>
    rw [pow_succ', ← ih, ← Tensor.array_mul]
    let e : (Fin (k+1) → Y) ≃ Y × (Fin k → Y) :=
      ⟨fun v => (v 0, Fin.tail v),fun p => Fin.cons p.1 p.2,
       fun v => Fin.cons_self_tail v,fun p => by simp⟩
    apply change_index _ _ e
    intro x
    rw [block, Fin.prod_univ_succ]
    rfl

def Formula (f : (I → Y) → F) (k r : ℕ) : Prop :=
  ∃ L : I → (Fin k → Y) → Fin r → F, ∀ x : I → Fin k → Y,
    block f k x = ∑ t, ∏ i, L i (x i) t

theorem read_rank {f : (I → Y) → F} {k r : ℕ}
    (h : Tensor.array f ^ k ≤ (r : Tensor F I)) : Formula f k r := by
  rw [← block_power, ← Tensor.diag_fin] at h
  obtain ⟨L,hL⟩ := h
  let M : I → (Fin k → Y) → Fin r → F := L
  refine ⟨M,fun x => ?_⟩
  have hx := hL x
  refine (Raw.coeff_ofTable _ (block f k) x).symm.trans (hx.trans ?_)
  change (∑ j : Fin r, ∏ i, ∑ t : Fin r,
    M i (x i) t * (if t = j then (1:F) else 0)) = _
  simp

theorem existence (hp : Geom.AdmitsPrices F) {m e : ℕ} {f : (Fin 3 → Y) → F}
    (h : Tensor.pad Unit (Tensor.array f) ≤ Format.resources F m e) :
    ∃ k : ℕ, 0 < k ∧ Formula f k (2^((Format.width m e+2)*k)) := by
  obtain ⟨k,hk,hr⟩ := Format.fixed_power hp h
  exact ⟨k,hk,read_rank hr⟩

end Word3.Decomposition
