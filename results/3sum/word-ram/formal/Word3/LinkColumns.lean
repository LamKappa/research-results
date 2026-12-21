import Word3.LinkSide

/-! The three read-only columns of the deployed rank state. No sorted
permutation of original values is inserted as an extra input. -/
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

def A (b : Orbit.Fixed p (25*m)) (x : Task p m W) : Side b x 26 where
  l := x.J.x.a
  val := x.J.x.A
  start := x.J.positions
  offset := 0
  label := x.J.D.x
  count := x.valid.admissible.lengthA
  range := by unfold Job.total Rank.Raw.total;omega
  low := le_rfl
  high := by have := x.areas;omega
  reg := by decide
  readings _ h := ⟨h.1.fixed.directory.aPos,h.1.fixed.directory.aCount,h.1.offsets.left⟩
  actual i := by
    have e : (⟨0+i.val,by unfold Rank.Raw.total;omega⟩ : Fin (Rank.Raw.total x.J.x)) =
        Fin.castAdd x.J.x.c (Fin.castAdd x.J.x.b i) := by ext;simp
    rw [e]
    simp [Job.all,Rank.Raw.allVectors,Fin.append_left,Job.D]

def B (b : Orbit.Fixed p (25*m)) (x : Task p m W) : Side b x 29 where
  l := x.J.x.b
  val := x.J.x.B
  start := x.J.positions+x.J.n
  offset := x.J.x.a
  label := x.J.D.y
  count := x.valid.admissible.lengthB
  range := by unfold Job.total Rank.Raw.total;omega
  low := Nat.le_add_right _ _
  high := by have := x.areas;omega
  reg := by decide
  readings _ h := ⟨h.1.fixed.directory.bPos,h.1.fixed.directory.bCount,h.1.offsets.right⟩
  actual i := by
    have e : (⟨x.J.x.a+i.val,by unfold Rank.Raw.total;omega⟩ : Fin (Rank.Raw.total x.J.x)) =
        Fin.castAdd x.J.x.c (Fin.natAdd x.J.x.a i) := rfl
    rw [e]
    simp [Job.all,Rank.Raw.allVectors,Fin.append_left,Fin.append_right,Job.D]

def C (b : Orbit.Fixed p (25*m)) (x : Task p m W) : Side b x 32 where
  l := x.J.x.c
  val := x.J.x.C
  start := x.J.positions+2*x.J.n
  offset := x.J.x.a+x.J.x.b
  label := x.J.D.z
  count := x.valid.admissible.lengthC
  range := le_rfl
  low := Nat.le_add_right _ _
  high := by have := x.areas;omega
  reg := by decide
  readings _ h := ⟨h.1.fixed.directory.cPos,h.1.fixed.directory.cCount,h.1.offsets.target⟩
  actual i := by
    have e : (⟨x.J.x.a+x.J.x.b+i.val,by unfold Rank.Raw.total;omega⟩ : Fin (Rank.Raw.total x.J.x)) =
        Fin.natAdd (x.J.x.a+x.J.x.b) i := rfl
    rw [e]
    simp [Job.all,Rank.Raw.allVectors,Fin.append_right,Job.D]

end Task
end Word3.Probe.Link.Launch
