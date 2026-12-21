import Word3.BatchBay

/-! A write cannot change the current slab, the two loop counters,
or any answer already placed by an earlier group. -/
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
namespace Board
variable (b : Board C Q U O)
include b

theorem release : Sink.Release b.prepared (page Q) (group Q) (position O) := by
  rintro ⟨⟨x,i⟩,orig⟩ D m h r
  let q := Q x
  let g := q.group i
  let y := q.put g r (O x) m
  have s : Step C Q U O x D orig (i.val+1) m := h.1.1
  obtain ⟨l,t,_⟩ := b.roomAt s.data
  have low : C.first+2 ≤ O x := l.trans t
  have high := q.cell_bound_at g r
  have before (j) (hj : j < O x) : y j = m j :=
    q.put_keep _ _ _ (fun _ => by omega)
  have after (j) (hj : q.base (O x) ≤ j) : y j = m j := by
    unfold Task.base at hj
    exact q.put_keep _ _ _ (fun _ => by omega)
  have hold (j) (_ : 9 ≤ j) (hj : j < O x ∨ (Q x).stop U (O x) ≤ j) : y j = m j :=
    hj.elim (before j) (fun h => after j ((Nat.le_add_right ..).trans h))
  have next : Step C Q U O x D orig (i.val+1) y :=
    ⟨b.stable s.data hold,fun j hi e p => (hold j hi p).trans (s.frame j hi e p),
      q.maint s.written r⟩
  have slab : q.Slab U g (q.base (O x)) y := fun j z a v =>
    (after _ (Nat.le_add_right ..)).trans (h.2 j z a v)
  exact ⟨⟨next,(before C.first (by omega)).trans h.1.2.1,
    (before (C.first+1) (by omega)).trans h.1.2.2⟩,slab⟩

theorem body : Does b.process.stage (fun j => (page Q j).groupCost U) b.process.next := by
  have load := b.bay.load b.at_group b.large
  have out := b.sink.deliver b.release
  apply Does.seq load out (fun _ => rfl) (fun _ => rfl) (fun _ s => ⟨s.1,s.2.2⟩)
  rintro ⟨⟨x,i⟩,orig⟩ D m y z _ _ g
  have h : Step C Q U O x D orig (i.val+1) z := g.ready.1.1
  have land : (Q x).landed ((Q x).group i) (O x) 0 z := g.written
  have fresh : Step C Q U O x D orig i.val z :=
    ⟨h.data,h.frame,(Q x).progress h.written land⟩
  exact ⟨fresh,g.ready.1.2⟩

theorem sweep : Does C (fun x => (Q x).bill U)
    (fun x D m => Step C Q U O x D m 0) :=
  b.process.fixed (L:=fun x => (Q x).groupCost U) b.toInterface.groups b.body

end Board
end Word3.DenseJob
