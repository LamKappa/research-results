import Word3.BatchScan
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

namespace Sink
variable (a : Sink C Q U u O B)
include a

theorem next (release : Release C Q u O) :
    Does a.sweep.stage (fun _ => 0) a.sweep.next := by
  let tick := fun j : Tour.Index (fun x => (Q x).reads) =>
    (Q j.1.1).ticket j.1.2
  have id : NatFast a.sweep.stage (fun j => (Q j.1.1).rid (tick j)) :=
    (a.sweep.index a.toInterface.visits.word).change (fun _ => (Task.ticket_id ..).symm)
  have h := a.narrow.toInterface.request (r:=tick) id
  have act := a.narrow.take (r:=tick) ⟨h.1,h.2⟩
  apply act.imp_room
  rintro ⟨⟨x,i⟩,orig⟩ D m y ⟨h₀,h₁,h₂⟩ hs k
  let z := (Q x).put (u x) ((Q x).ticket i) (O x) m
  change Keep z y (C.first+2) (C.fence x) at k
  change C.first+2 ≤ C.fence x at hs
  change ScanState C Q u O x D orig (i.val+1) m at h₀
  have lo := (a.fit h₀.ready).1
  have before (j : ℕ) (hj : j < C.first+2) : y j = m j := by
    apply (k j (.inl hj)).trans
    apply Task.put_keep
    intro _; omega
  have st : ScanState C Q u O x D orig i.val z := by
    refine ⟨release h₀.ready _,?_,(Q x).land_next _ h₀.written⟩
    intro j hl e hp
    have cut := (Q x).cell_bound_at (u x) ((Q x).ticket i)
    apply Eq.trans _ (h₀.frame j hl e hp)
    apply Task.put_keep
    dsimp only at hp
    intro _;omega
  refine ⟨a.sweep.change st (k.expand (Nat.le_add_right ..) le_rfl),?_,?_⟩
  · exact (before C.first (by omega)).trans h₁
  · exact (before (C.first+1) (by omega)).trans h₂

theorem deliver (release : Release C Q u O) :
    Does C (fun x => (Q x).reads) (fun x D m => ScanState C Q u O x D m 0) :=
  (a.sweep.fixed (L:=fun _ => 0) a.toInterface.visits (a.next release)).widen
    (fun _ => by simp)

end Sink
end Word3.DenseJob
