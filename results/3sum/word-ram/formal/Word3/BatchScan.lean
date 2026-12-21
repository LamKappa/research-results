import Word3.BatchTarget

/-! Sweep exactly one suffix of the request order. Arbitrary holes
and rows already assigned to a different group stay unchanged. -/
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

namespace Task
variable (a : Task T w) (v : a.Chunk)

def ticket (i : Fin a.reads) : a.Request := a.requestOrder.symm i
theorem ticket_id (i : Fin a.reads) : a.rid (a.ticket i) = i.val :=
  congrArg Fin.val (a.requestOrder.apply_symm_apply i)

def landed (v : a.Chunk) (o i : ℕ) (m : Store) :=
  ∀ j : a.Request, i ≤ a.rid j → a.hit v j →
    m (o+a.cell v j) = a.payload v j

theorem land_next {o : ℕ} {i : Fin a.reads} (h : a.landed v o (i.val+1) y) :
    a.landed v o i.val (a.put v (a.ticket i) o y) := by
  intro j hj g
  by_cases he : j = a.ticket i
  · subst j
    exact a.put_at _ _ _ _ g
  · have hn : a.rid j ≠ i.val := fun h₀ => he (a.requestOrder.injective
      (Fin.ext (h₀.trans (a.ticket_id i).symm)))
    have ne : o+a.cell v j ≠ o+a.cell v (a.ticket i) :=
      fun he' => he (a.exact_slot _ _ (Nat.add_left_cancel he')).1
    exact (a.put_keep _ _ _ (fun _ => ne)).trans (h _ (by omega) g)

end Task

namespace Sink
variable (a : Sink C Q U u O B)
def Release (C : Context X) (Q : X → Task T w) (u : (x : X) → (Q x).Chunk) (O : X → ℕ) :=
  ∀ {x D m}, C.ready x D m → ∀ r, C.ready x D ((Q x).put (u x) r (O x) m)

structure ScanState (C : Context X) (Q : X → Task T w) (u : (x : X) → (Q x).Chunk) (O : X → ℕ)
    (x : X) (D : Device) (m : Store) (i : ℕ) (y : Store) : Prop where
  ready : C.ready x D y
  frame : Outside C O (fun z => O z+(Q z).cells) x m y
  written : (Q x).landed (u x) (O x) i y

def sweep (a : Sink C Q U u O B) : Tour C (fun x => (Q x).reads) where
  state := ScanState C Q u O
  change := by
    intro x D m i y z h k
    have l := (a.fit h.ready).1
    refine ⟨C.stable h.ready k,fun j lo e p => (k _ e).trans (h.frame j lo e p),?_⟩
    intro j hj hv
    exact (k _ (.inr (l.trans (Nat.le_add_right ..)))).trans (h.written j hj hv)
  start := by
    intro x D m y h k
    refine ⟨C.stable h k,fun _ _ e _ => k _ e,?_⟩
    intro j hj
    exact (Nat.not_le.mpr ((Q x).requestOrder j).isLt hj).elim

include a
theorem embed : Embeds a.sweep.stage C (fun j => j.1.1) :=
  a.sweep.inside fun h => h.ready

theorem narrow :
    Sink a.sweep.stage (fun j => Q j.1.1) U (fun j => u j.1.1)
      (fun j => O j.1.1) (fun j => B j.1.1) :=
  ⟨a.toInterface.pull a.embed,a.chunk.pull a.embed,a.embed.nat a.start,a.embed.nat a.base,
    fun h => a.fit h.1.ready,fun h => a.held h.1.ready⟩

end Sink
end Word3.DenseJob
