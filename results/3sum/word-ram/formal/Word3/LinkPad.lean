import Word3.LinkEnd
import Word3.BatchInterface

/-! Pad the unused suffix by zero coordinates. The physical column
ordinal is unchanged because coordinate zero is least significant. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Pad
open Rank

variable {u l : ℕ}

def extend (p : ℕ) [Fact p.Prime] (_h : u ≤ l) :
    Dig p u →ₗ[ZMod p] Dig p l where
  toFun x i := if h : i.val < u then x ⟨i.val,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i.val < u <;> simp [h]
  map_smul' k x := by
    funext i
    by_cases h : i.val < u <;> simp [h]

theorem extend_at (h : u ≤ l) (x : Dig p u) (i : Fin u) :
    extend p h x (Fin.castLE h i) = x i := by
  simp [extend,i.isLt]

theorem inject (h : u ≤ l) : Function.Injective (extend p h) := by
  intro x y eq
  funext i
  rw [←extend_at h x i,eq,extend_at]

theorem label (h : u ≤ l) (x : Dig p u) :
    (Numbering.labels p l (extend p h x)).val = (Numbering.labels p u x).val := by
  let a := Numbering.labels p u x
  let e := (ZMod.finEquiv p).toEquiv.symm
  let b : Fin (p^l) := ⟨a.val,a.isLt.trans_le (Nat.pow_le_pow_right (NeZero.pos p) h)⟩
  have eq : extend p h x = (Numbering.labels p l).symm b := by
    funext i
    apply e.injective
    apply Fin.ext
    have z := Numbering.raw_digit e b i
    by_cases q : i.val < u
    · let j : Fin u := ⟨i.val,q⟩
      have h1 := Numbering.raw_digit e a j
      change (e ((Numbering.labels p u).symm (Numbering.labels p u x) j)).val = _ at h1
      rw [Equiv.symm_apply_apply] at h1
      have hi : i = Fin.castLE h j := Fin.ext rfl
      rw [hi,extend_at]
      exact h1.trans z.symm
    · have h0 : extend p h x i = 0 := by simp [extend,q]
      have hb : b.val < p^i.val := a.isLt.trans_le (Nat.pow_le_pow_right (NeZero.pos p) (by omega))
      rw [h0]
      rw [Nat.div_eq_of_lt hb,Nat.zero_mod] at z
      have hzero : e 0 = 0 := map_zero (ZMod.finEquiv p).symm
      rw [hzero,Fin.val_zero]
      exact z.symm
  rw [eq,Equiv.apply_symm_apply]

theorem series {X : Type} {C : Context X} {u l : X → ℕ}
    {v : (x : X) → Dig p (u x)} (wu : Width C u) (wl : Width C l)
    (h : ∀ x, u x ≤ l x) (read : Series C v) :
    Series C (N:=l) (fun x => extend p (h x) (v x)) :=
  Series.of_label wl ((read.label wu).change (fun x => (label (h x) (v x)).symm))

end Pad
end Word3.Probe.Link.Launch
