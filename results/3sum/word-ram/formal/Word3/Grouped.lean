import Word3.Carry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image

/-! Compression by value, with equality against the two position-level
output specifications. Repeated targets can each use the same value row. -/
namespace Word3.Grouped
open Instance

variable {l m : ℕ}

def keys (v : Fin l → ℤ) := Finset.univ.image v

def mass (v f : Fin l → ℤ) (a : ℤ) : ℤ :=
  ∑ i, if v i = a then f i else 0

theorem mem_keys {v : Fin l → ℤ} {a : ℤ} : a ∈ keys v ↔ ∃ i, v i = a := by
  simp [keys]

theorem key_mem (v : Fin l → ℤ) (i : Fin l) : v i ∈ keys v :=
  mem_keys.mpr ⟨i,rfl⟩

theorem card_keys (v : Fin l → ℤ) : (keys v).card ≤ l := by
  simpa [keys] using Finset.card_image_le (s := Finset.univ) (f := v)

def representative (v : Fin l → ℤ) (a : ℤ) : Option (Fin l) :=
  (List.finRange l).find? fun i => v i == a

theorem rep_ok {v : Fin l → ℤ} {a : ℤ} (ha : a ∈ keys v) :
    ∃ i, representative v a = some i ∧ v i = a := by
  obtain ⟨i,hi⟩ := mem_keys.mp ha
  unfold representative
  cases e : (List.finRange l).find? (fun j => v j == a) with
  | none =>
    have hn := List.find?_eq_none.mp e i (by simp)
    simp [hi] at hn
  | some j => exact ⟨j,rfl,by simpa using List.find?_some e⟩

theorem mass_sum (v f : Fin l → ℤ) (H : ℤ → ℤ) :
    ∑ a ∈ keys v, mass v f a * H a = ∑ i, f i * H (v i) := by
  simp only [mass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [ite_mul, key_mem]

def joined (x : Instance) (c : ℤ) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) : ℤ :=
  ∑ a ∈ keys x.A, ∑ b ∈ keys x.B,
    if a+b = c then mass x.A f a * mass x.B g b else 0

def original (x : Instance) (c : ℤ) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) : ℤ :=
  ∑ i, ∑ j, if x.A i + x.B j = c then f i * g j else 0

theorem joined_eq (x : Instance) (c : ℤ) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) :
    joined x c f g = original x c f g := by
  let H (a b : ℤ) : ℤ := if a+b=c then 1 else 0
  calc
    joined x c f g =
        ∑ a ∈ keys x.A, mass x.A f a * ∑ b ∈ keys x.B, mass x.B g b * H a b := by
      simp [joined, H, Finset.mul_sum, mul_ite]
    _ = ∑ i, f i * ∑ b ∈ keys x.B, mass x.B g b * H (x.A i) b :=
      mass_sum _ _ (fun a => ∑ b ∈ keys x.B, mass x.B g b * H a b)
    _ = original x c f g := by
      simp only [mass_sum]
      simp [original, H, Finset.mul_sum, mul_ite]

private theorem filtered {α : Type} (p : α → Bool) (f : α → ℤ) (xs : List α) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h, ih]

private theorem eachFin (f : Fin l → ℤ) : ((List.finRange l).map f).sum = ∑ i, f i := by
  have ht : (List.finRange l).toFinset = Finset.univ := by ext; simp
  rw [← List.sum_toFinset f (List.nodup_finRange l), ht]

private theorem flat {α β : Type} (xs : List α) (ys : α → List β) (f : β → ℤ) :
    ((xs.flatMap ys).map f).sum = (xs.map fun x => ((ys x).map f).sum).sum := by
  induction xs <;> simp_all

theorem position_eq (x : Instance) (k : Fin x.c) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) :
    joined x (x.C k) f g = ((x.pairs k).map fun p => f p.1 * g p.2).sum := by
  rw [joined_eq, original, pairs, filtered, flat, eachFin]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.map_map, eachFin]
  simp

private theorem ones {α : Type} (xs : List α) :
    (xs.map fun _ => (1 : ℤ)).sum = (xs.length : ℤ) := by
  induction xs <;> simp_all [add_comm]

theorem position_count (x : Instance) (k : Fin x.c) :
    joined x (x.C k) (fun _ => 1) (fun _ => 1) = ((x.pairs k).length : ℤ) := by
  rw [position_eq]
  simp only [one_mul]
  exact ones _

theorem position_weight (x : Instance) (k : Fin x.c) :
    joined x (x.C k) x.f x.g = x.weighted k := position_eq x k x.f x.g

/-- A true compressed key pair yields original indices, without assuming
that signed weight or total product is nonzero. -/
theorem witness {x : Instance} {a b : ℤ} (ha : a ∈ keys x.A) (hb : b ∈ keys x.B)
    {c : ℤ} (hs : a+b=c) :
    ∃ i j, representative x.A a = some i ∧ representative x.B b = some j ∧
      x.A i + x.B j = c := by
  obtain ⟨i,hi,hx⟩ := rep_ok ha
  obtain ⟨j,hj,hy⟩ := rep_ok hb
  exact ⟨i,j,hi,hj,by rw [hx,hy,hs]⟩

end Word3.Grouped
