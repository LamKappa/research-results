import BOne.SweepKron
import BOne.VectorSites
import BOne.RepeatRun

/-! Realization of the digit recurrence. The static sum unrolls
only the fixed alphabet. All vector entries come from explicit loads. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace BOne.Mix
open Word3 Word3.Kron Word3.Ram BOne.Arrays
variable {X : Type} {C : Context X} {r : ℕ} {d : X → ℕ} (M : Mat r)
  {v : (x : X) → Vec r (d x)}

def axis (r : ℕ) (d : X → ℕ) (x : X) := r^d x
abbrev digits (r : ℕ) (n : ℕ) := Numbering.vectors (Equiv.refl (Fin r)) n
def stack {d : X → ℕ} (v : (x : X) → Vec r (d x)) (x : X) (i : ℕ)
    (j : Fin (axis r d x)) := partialAt M (v x) i ((digits r _).symm j)

theorem safe (w : Width C d) (b : Light C (d:=d) v) : Iter.Safe C d (stack M v) := by
  obtain ⟨u,h⟩ := b
  obtain ⟨j,hj⟩ := w.short.pow r
  obtain ⟨k,hk⟩ := w.short.pow (height M)
  refine ⟨j+(k+u),fun x i _ l => ?_⟩
  apply (bounded M (v x) (h x) i _).trans
  rw [pow_add,pow_add]
  exact Nat.mul_le_mul (hj x) (Nat.mul_le_mul_right _ (hk x))

theorem output (w : Width C d) (b : Light C (d:=d) v) :
    Light C (d:=d) (fun x => action M (v x)) := by
  obtain ⟨k,hk⟩ := safe M w b
  refine ⟨k,fun x j => ?_⟩
  simpa only [stack,Equiv.symm_apply_apply,final] using hk x 0 (Nat.zero_le _) (digits r _ j)

theorem pass (hr : 0 < r) (w : Width C d) :
    Iter.Step C d (axis r d) (fun x _ => axis r d x) (stack M v) := by
  intro Y E π e i hi read
  refine pointwise ((w.pull e).capacity r) ?_
  intro Z H ρ a j hj
  let u := e.chain a
  let z := fun y => (digits r (d (π (ρ y)))).symm (j y)
  have sz : Series H (N:=fun y => d (π (ρ y))) z :=
    unpack (Equiv.refl _) hr (w.pull u) j hj
  have pd := a.nat hi
  have pick := sz.read (fun y => i (ρ y)) pd
  let term := fun y b => M (z y (i (ρ y))) b *
    partialAt M (v (π (ρ y))) ((i (ρ y)).val+1) (Function.update (z y) (i (ρ y)) b)
  have one (b : Fin r) : Ram.Fast H (fun y => term y b) := by
    have upd := Arrays.update (i:=fun y => i (ρ y)) sz pd b
    have get := read a (fun y => digits r _ (Function.update (z y) (i (ρ y)) b))
      (upd.pack (w.pull u) hr (Equiv.refl _))
    exact ((signed pick (fun l => M l b)).mul get).change fun _ => by
      simp only [term,stack,Equiv.symm_apply_apply]
  exact (fixedSum (F:=term) one Finset.univ).change fun y =>
    (recur M (v (π (ρ y))) (z y) (i (ρ y))).symm

end BOne.Mix
