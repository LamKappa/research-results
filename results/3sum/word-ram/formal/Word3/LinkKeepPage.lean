import Word3.LinkPageResult

/-! The dense call and every subsequent correction may use different
low scratch words. Equality of the explicitly protected data suffices
for reusing the same page specification. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {U : ℕ}
namespace Page
variable {x : Page p m W U} {D : Device} {mem : Store}
  {Y : Type} {E : Context Y} {π : Y → Page p m W U} {a f : Y → ℕ}
variable {out : Store} {r w : ℕ}

def Kept (x : Page p m W U) (before after : Store) :=
  x.J.intact before after ∧
  ∀ i, x.J.tmp ≤ i → i < x.sh.base → after i=before i

theorem Kept.trans {y : Store} (h : x.Kept mem y) (g : x.Kept y out) :
    x.Kept mem out :=
  ⟨h.1.trans g.1,fun i hl hu => (g.2 _ hl hu).trans (h.2 i hl hu)⟩

theorem Ready.move (h : Ready b x mem) (fit : x.J.Fits r w) (kept : x.Kept mem out) :
    Ready b x out := by
  have reg := fit.regions x.task.valid
  have := reg.order
  have locked := kept.1.2
  have old : x.J.preserve mem out := by
    intro i hi
    unfold Job.retainedSlot Job.inputSlot at hi
    exact locked _ (by unfold Job.static;omega)
  have hs (i : ℕ) (hi : Rank.Deploy.header rankOrder ≤ i) (ht : i < x.J.tmp) :=
    locked i (.inr (.inr (.inr ⟨hi,ht⟩)))
  have hshift : Schedule.Stored out x.J.M (candidate b x.task.a) := by
    intro i j
    have hs' : x.J.size = x.task.a * bitsPer p m x.task.a := x.task.size
    have a : i.val < x.task.a := i.isLt
    have c : j.val < bitsPer p m x.task.a := j.isLt
    have g := Nat.mul_le_mul_right (bitsPer p m x.task.a) a
    rw [Nat.succ_mul] at g
    have eq := reg.matrixEnd
    exact (hs (x.J.M+i.val*bitsPer p m x.task.a+j.val) (by omega) (by omega)).trans
      (h.shift i j)
  refine ⟨h.fixed.move x.task.valid reg old,Job.offsets_move reg x.task.valid h.offsets
    (fun _ _ _ => hs _ (by omega) (by omega)),
    h.labels.move (fun _ _ _ => hs _ (by omega) (by omega)),
    h.counts.move (fun _ _ _ => hs _ (by omega) (by omega)),hshift,
    (hs _ (by unfold Task.H;omega) (by unfold Task.H;omega)).trans h.src,
    (hs _ (by unfold Task.H;omega) (by unfold Task.H;omega)).trans h.base,?_,?_⟩
  · intro a ha
    have := Task.primary_lt ha
    have lo : x.J.tmp ≤ x.sh.location := x.sh.lo
    have hi : x.sh.location + (x.J.x.a+x.J.x.b) ≤ x.sh.base := x.sh.high
    exact (kept.2 _ (by omega) (by omega)).trans (h.weights.1 _ ha)
  · intro a ha
    have := Task.primary_lt ha
    have lo : x.J.tmp ≤ x.sh.location := x.sh.lo
    have hi : x.sh.location + (x.J.x.a+x.J.x.b) ≤ x.sh.base := x.sh.high
    exact (kept.2 _ (by omega) (by omega)).trans (h.weights.2 _ ha)

end Page
end Word3.Probe.Link.Launch
