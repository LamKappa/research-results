import BOne.FindWorkspace

/- Adapted from Word3/ResolveBuild.lean in W1 for the B1 integer design. -/

/-! A single execution constructs two deletion lists and both inverse
    dictionaries. All prior live input columns survive. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

variable {W : X → ℕ}

namespace Build
variable (b : Build C V W)
include b

theorem both_lists :
    ArrayRun.Run C (fun x => 2*C.n x) W (fun x => recordsA (W x) (C.n x)) (Lists V W C) := by
  have h₁ := sift (a:=b.space.sub (fun _ => le_rfl)
    (fun x => (order (W x) (C.n x)).2.1.trans
      ((order (W x) (C.n x)).2.2.1.trans (order (W x) (C.n x)).2.2.2)))
    b.read b.data.raw.left b.roomA (P:=fun x => (V x).removeA) b.data.removeA
  have h₂ := sift (a:=b.space.sub (fun x => (order (W x) (C.n x)).1)
    (fun x => (order (W x) (C.n x)).2.2.1.trans (order (W x) (C.n x)).2.2.2))
    b.cursor b.data.raw.right b.roomB (P:=fun x => (V x).removeB) b.data.removeB
  have h := h₁.follow h₂ b.space.low (fun _ => Nat.le_add_right ..)
    (fun _ => Nat.le_add_right ..) (sifted_stable b.roomA)
  exact Does.widen h (fun x => by
    have := (b.data.raw.valid x).lengthA
    have := (b.data.raw.valid x).lengthB
    omega)

theorem both_indices :
    ArrayRun.Run C (fun x => 2*C.n x) (fun x => recordsA (W x) (C.n x))
      (fun x => stop (W x) (C.n x)) (Indexes V W C) := by
  have h₀ (x : X) : W x ≤ recordsA (W x) (C.n x) :=
    (order (W x) (C.n x)).1.trans (order (W x) (C.n x)).2.1
  have h₁ := build_index b.data.labelsA b.locA
    (b.space.sub h₀ (fun x => (order (W x) (C.n x)).2.2.2))
  have h₂ := build_index b.data.labelsB b.locB
    (b.space.sub (fun x => (h₀ x).trans (order (W x) (C.n x)).2.2.1) (fun _ => le_rfl))
  have h := h₁.follow h₂ (fun x => ⟨(b.space.low x).1,(b.space.low x).2.trans (h₀ x)⟩)
    (fun _ => Nat.le_add_right ..) (fun _ => Nat.le_add_right ..) (keyed_stable b.data.labelsA)
  exact Does.widen h (fun x => by
    have := (b.data.raw.valid x).lengthA
    have := (b.data.raw.valid x).lengthB
    omega)

theorem run :
    ArrayRun.Run C (fun x => 4*C.n x) W (fun x => stop (W x) (C.n x)) (Stock V W C) := by
  have h := b.both_lists.follow b.both_indices b.space.low
    (fun x => (order (W x) (C.n x)).1.trans (order (W x) (C.n x)).2.1)
    (fun x => (order (W x) (C.n x)).2.2.1.trans (order (W x) (C.n x)).2.2.2)
    b.lists_stable
  exact Does.widen h (fun _ => by omega)

def prepared (b : Build C V W) : Context X :=
  ArrayRun.use C W (fun x => stop (W x) (C.n x)) (Stock V W C)
    (fun x => (b.space.low x).2) b.stable

theorem previous : Embeds b.prepared C id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩

theorem reads : Reads b.prepared V := b.data.pull b.previous

end Build
end BOne.Resolve
