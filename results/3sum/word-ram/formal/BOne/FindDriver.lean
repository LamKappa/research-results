import BOne.FindPower
import BOne.FindMounted

/- Adapted from Word3/ResolveDriver.lean in W1 for the B1 integer design. -/

/-! A single paid tour body for sequential work and archive intervals.
No contents are prescribed for the workspace or the current archive slot.
The prior slots are preserved by the program's frame. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X : Type} {V : X → View T w} {W R : X → ℕ}

structure Driver (V : X → View T w) (W R : X → ℕ) : Prop where
  out : NatFast (mounted V W R) (fun x => (V x).out)
  work : NatFast (mounted V W R) W
  bank : NatFast (mounted V W R) R
  low : ∀ x, Setup.front (V x).u ≤ W x
  gap : ∀ x, stop (W x) (V x).n ≤ R x

namespace Driver
variable (a : Driver V W R)
include a

theorem above (x : X) : W x ≤ R x := by
  have h := a.gap x
  rw [stop_eq] at h
  exact (Nat.le_add_right ..).trans h

theorem area : Area (mounted V W R) W (fun x => need (V x).u (R x)) := by
  refine ⟨(by decide : 17 ≤ 20),fun x =>
    ⟨(Nat.le_succ 17).trans (Setup.front_le _),a.low x⟩,fun h => h.space,?_⟩
  intro x D r y h e
  have hw := h.control
  refine h.move (e _ le_rfl (.inl (by decide : 17 < 20)) (.inl (by omega)))
    (e _ (by decide) (.inl (by decide : 18 < 20)) (.inl (by omega))) ?_
  intro j hj hk
  exact e _ ((Nat.le_succ 17).trans ((Setup.front_le _).trans hj)) (.inr hj) (.inl hk)

theorem layout : Layout (mounted V W R) V W R := by
  have high (x : X) : R x ≤ dest (V x).u (R x) := Nat.le_add_right ..
  have size (x : X) : dest (V x).u (R x) ≤ need (V x).u (R x) :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨⟨mounted_reads a.out a.gap,a.work,
      a.area.sub (fun _ => le_rfl) (fun x => (a.gap x).trans ((high x).trans (size x)))⟩,
    a.bank,a.area.sub a.above size,fun x => .inl (a.gap x)⟩

theorem body : Does (mounted V W R) (fun x => allowance (V x).u)
    (Committed (mounted V W R) V W R) := a.layout.capped

theorem slot_keep {x : X} {D : Device} {r y : Store}
    (h : Committed (mounted V W R) V W R x D r y)
    {j : ℕ} (hj : 17 ≤ j) (hk : j < 20 ∨ Setup.front (V x).u ≤ j)
    (lt : j < W x) : y j = r j :=
  h.2.1 _ hj hk (.inl lt) (.inl (lt.trans_le ((a.above x).trans ((V x).bound _).1)))

theorem controls {x : X} {D : Device} {r y : Store}
    (h : Committed (mounted V W R) V W R x D r y) :
    y 17 = r 17 ∧ y 18 = r 18 ∧ y 19 = r 19 := by
  have keep {j : ℕ} (l : 17 ≤ j) (g : j < 20) :=
    a.slot_keep h l (.inl g) (g.trans_le h.1.control)
  exact ⟨keep le_rfl (by decide),keep (by decide) (by decide),keep (by decide) (by decide)⟩

theorem banks {x : X} {D : Device} {r y : Store}
    (h : Committed (mounted V W R) V W R x D r y)
    (i : ℕ) (l : Setup.front (V x).u ≤ i) (g : i < Setup.tail (V x).u) :
    y i = r i :=
  a.slot_keep h ((Nat.le_succ 17).trans ((Setup.front_le _).trans l)) (.inr l)
    (g.trans_le h.1.preserved)

end Driver
end BOne.Resolve
