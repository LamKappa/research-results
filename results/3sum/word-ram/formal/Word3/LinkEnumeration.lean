import Word3.LinkCorrectCode
import Word3.AxisRead

/-! Enumerating fixed-alphabet vectors and their Cartesian products.
Only the finite alphabet is ordered once. Each varying-length vector
uses the digits of its integer ordinal, least significant first. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}

variable {A B : Type} [Fintype A] [Fintype B] {r : ℕ}

def expandDigit (pos : 0 < Fintype.card A) (r z : ℕ) : Fin r → A :=
  fun i => (Fintype.equivFin A).symm
    ⟨z / (Fintype.card A)^i.val % (Fintype.card A),Nat.mod_lt _ pos⟩

theorem expand_digit_inj (pos : 0 < Fintype.card A) (r : ℕ) :
    Indexes univ (expandDigit pos r) := by
  apply index_of_inj (fun _ _ => mem_univ _)
  intro i hi j hj e
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at hi hj
  let E := Numbering.vectors (Fintype.equivFin A) r
  have eq (i : ℕ) (hi : i<Fintype.card A ^ r) : expandDigit pos r i = E.symm ⟨i,hi⟩ := rfl
  rw [eq _ hi,eq _ hj] at e
  exact congrArg Fin.val (E.symm.injective e)

theorem digit_series (pos : 0 < Fintype.card A) (w : Width C n) {z : X → ℕ}
    (hz : NatFast C z) :
    Series C (N:=n) (fun x => expandDigit pos (n x) (z x)) := by
  constructor
  intro Y E π e j hj
  apply Ram.Static.decode _ (Ram.code_inj A)
  apply ((e.nat hz).fixedDigit hj ((e.length w.short).of_le (fun y => (j y).isLt.le)) _ pos).change
  intro y
  simp only [Ram.encode,expandDigit,Equiv.apply_symm_apply]

theorem split_index {x : ℕ → A} {y : ℕ → B}
    (u : Indexes univ x) (v : Indexes univ y) : Indexes univ (splitRow x y) := by
  have q := u.product (y:=y) (fun hi hj e =>
    v.inj (by rw [card_univ];exact hi) (by rw [card_univ];exact hj) e)
  rw [univ_product_univ] at q
  exact q

section
variable {d j : ℕ}

def moveAt (h : j ≤ d) (i : ℕ) := flip h (bitString j (i+1))

theorem move_index (h : j ≤ d) : Indexes (Probe.moves h) (moveAt h) := by
  have size := moves_count h
  apply index_of_inj
  · intro i hi
    have he : bitString j (i+1) ≠ 0 := by
      intro hz
      have ht := weightOf_bits (show i+1 < 2^j by omega)
      rw [hz] at ht
      simp [weightOf] at ht
    exact mem_image.mpr ⟨_,mem_erase.mpr ⟨he,mem_univ _⟩,rfl⟩
  · intro u hu v hv e
    have he := congrArg weightOf (flip_inj h e)
    change weightOf (bitString j (u+1)) = weightOf (bitString j (v+1)) at he
    rw [weightOf_bits (by omega),weightOf_bits (by omega)] at he
    omega

end
end Word3.Probe.Link
