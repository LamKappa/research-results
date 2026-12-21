import Word3.BatchWrite

/-! Direct reads of the full transformed slab. All assertions here
refer to physical memory, including the source for an inactive cell. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}
variable {B : X → ℕ} {U : Panel.Engine T} {x : X} {D : Device} {s y z : Store}
variable {O : X → ℕ} {r : (x : X) → (Q x).Request}

structure Sink (C : Context X) (Q : X → Task T w) (U : Panel.Engine T)
    (u : (x : X) → (Q x).Chunk) (O B : X → ℕ) : Prop extends Interface C Q where
  chunk : Group C Q u
  start : NatFast C O
  base : NatFast C B
  fit : ∀ {x D m}, C.ready x D m →
    C.fence x ≤ O x ∧ O x+(Q x).cells ≤ B x ∧ B x+(Q x).cap U ≤ D.words
  held : ∀ {x D m}, C.ready x D m → (Q x).Slab U (u x) (B x) m

namespace Sink
variable (a : Sink C Q U u O B)
include a

theorem read (g : Scan C Q r) : Fast C (fun x => (Q x).payload (u x) (r x)) := by
  have idx := read_at a.toInterface a.chunk g U
  apply Fast.load (a.base.add idx)
  · intro x D m h
    have hi := (Q x).fetch_bound U (u x) ((Q x).item (r x)) (r x).2
    exact ⟨(Nat.add_lt_add_left hi _).trans_le (a.fit h).2.2,a.held h _ _ _ _⟩
  · refine ⟨2*w+16,fun x => ?_⟩
    rw [←a.size x]
    exact Task.payload_small ..

theorem take (g : Scan C Q r) :
    Does C (fun _ => 0) (Quiet C fun x => (Q x).put (u x) (r x) (O x)) := by
  have addr := a.start.add (write_at a.toInterface a.chunk g)
  have h₀ := owner_id a.toInterface a.chunk g
  have h₁ := a.chunk.number a.toInterface
  have safe {x D m} (h : C.ready x D m) : O x + whereFor Q u r x < D.words := by
    have k := (a.fit h).2
    exact (Nat.add_lt_add_left ((Q x).cell_bound_at (u x) (r x)) _).trans_le
      (k.1.trans ((Nat.le_add_right ..).trans k.2))
  have ready : Tests C (fun x => (Q x).hit (u x) (r x)) :=
    Tests.change (P:=fun x => (Q x).gid (ownerFor Q u r x)=(Q x).gid (u x))
      (h₀.eq h₁) (fun _ => Iff.rfl)
  exact Does.maybe ready addr (a.read g) safe

end Sink
end Word3.DenseJob
