import Word3.LinkMatrix

/-! Computing physical output offsets from a compact ordinal.
The target position held by the rank evaluator is global, so the
two preceding lengths must be subtracted explicitly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}
variable {Y : Type} {E : Context Y} {π : Y → Task p m W} {a f : Y → ℕ}

theorem lengths (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.x.a) ∧
    NatFast (ctx b W) (fun x => x.J.x.b) ∧
    NatFast (ctx b W) (fun x => x.J.x.c) := by
  refine ⟨?_,?_,?_⟩
  · apply fixed (ctx b W).self (H+16) _ (fun _ _ h => h.1.fixed.saved.a)
    · intro x
      have := x.areas
      have := x.valid.admissible.lengthA
      change x.J.x.a ≤ x.J.tmp
      omega
    · intro x
      have := x.areas
      simp only [H,Job.static,id_eq];omega
  · apply fixed (ctx b W).self (H+17) _ (fun _ _ h => h.1.fixed.saved.b)
    · intro x
      have := x.areas
      have := x.valid.admissible.lengthB
      change x.J.x.b ≤ x.J.tmp
      omega
    · intro x
      have := x.areas
      simp only [H,Job.static,id_eq];omega
  · apply fixed (ctx b W).self (H+18) _ (fun _ _ h => h.1.fixed.saved.c)
    · intro x
      have := x.areas
      have := x.valid.admissible.lengthC
      change x.J.x.c ≤ x.J.tmp
      omega
    · intro x
      have := x.areas
      simp only [H,Job.static,id_eq];omega

theorem capacity (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.volume) :=
  (lengths b W).2.2.mul ((high_width b W).capacity p)

theorem read_row (e : Embeds E (ctx b W) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).J.x.C).card) :
    NatFast E (fun y => primaryIndex (π y).J.x.C (item (π y).J.x.C (j y))) := by
  have c := position_fast (C b) e j hj hi
  have n := e.nat ((lengths b W).1.add (lengths b W).2.1)
  apply (c.sub n).change
  intro y
  exact Nat.add_sub_cancel_left _ _

theorem location (e : Embeds E (ctx b W) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (π y).J.x.C).card)
    {g : (y : Y) → Direct p (directRows p m (π y).a)}
    {f : (y : Y) → Full p (25*m) (π y).a}
    (hg : Series E g) (hf : Series E f) :
    NatFast E (fun y => (π y).matrix.atWord (item (π y).J.x.C (j y),g y,f y)) :=
  ((read_row e j hj hi).mul (e.nat ((high_width b W).capacity p))).add (column e hg hf)

end Task
end Word3.Probe.Link.Launch
