import Word3.LinkStageZero

/-! The deployed panel is sufficient even when no high or low row has
yet been selected. The shift coefficients, pointers and weights are
drawn from the caller region. -/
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
variable {κ k : ℕ} {T : Routes.Kit κ p m k}

namespace Stage
variable {x : Stage T W U} {D : Device} {mem : Store} {Y : Type}
  {E : Context Y} {π : Y → Stage T W U} {a f : Y → ℕ}

variable {s K : ℕ} {out : Store}

theorem Ready.of_panel {phase : ℕ}
    (h : x.J.Panel x.l x.t x.plan phase x.sh.location x.sh.base x.sh.fa x.sh.fb mem)
    (r : Schedule.Stored mem x.J.M (candidate T.block x.a)) :
    x.Ready mem := by
  refine ⟨h.fixed,h.offsets,h.labels,h.counts,r,h.weights,h.scratch,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl,he⟩ := Task.primary_ok ha
    rw [he]
    exact h.left i
  · intro a ha
    obtain ⟨i,rfl,he⟩ := Task.primary_ok ha
    rw [he,←Nat.add_assoc]
    exact h.right i

def Kept (x : Stage T W U) (before after : Store) :=
  x.J.intact before after ∧
    ∀ i, x.J.tmp ≤ i → i < x.sh.base → after i=before i

theorem point (h : x.Ready mem) :
    Host.point x.sh.base s D (ctx T W U) x mem := by
  refine ⟨?_,mem,h,?_⟩
  · change x.sh.base ≤ x.sh.base-9+9
    omega
  intro i hi
  have := HeldSlot.bounds _ hi
  change mem (9+(i-9))=mem i
  rw [Nat.add_sub_of_le (by omega)]

theorem visible (h : x.Ready mem) (kept : x.Kept mem out) :
    Host.point x.sh.base s D (ctx T W U) x out := by
  refine ⟨?_,mem,h,?_⟩
  · change x.sh.base ≤ x.sh.base-9+9
    omega
  intro i hi
  have := HeldSlot.bounds _ hi
  change out (9+(i-9))=mem i
  rw [Nat.add_sub_of_le (by omega)]
  rcases hi with hi|hi
  · exact kept.1.2 i hi
  · exact kept.2 _ hi.1 hi.2

theorem stable (h : Host.point x.sh.base s D (ctx T W U) x mem)
    (e : Host.quiet x.sh.base s mem out) :
    Host.point x.sh.base s D (ctx T W U) x out := by
  have h0 : Input x (Host.localDev D x.sh.base s mem) := h
  obtain ⟨y,hy,eq⟩ := h0.read
  refine ⟨h0.bound,y,hy,?_⟩
  intro i hi
  have := HeldSlot.bounds _ hi
  exact (e (9+(i-9)) (by omega) (.inr (by omega)) (.inl (by omega))).trans (eq _ hi)

theorem zero_emit (zero : x.t=0) {body : Ram.Code} {price : ℕ}
    (boot : Achieves D body mem price fun n => x.Kept mem n ∧ x.Written (x.sh.base+K) n) :
    x.J.emitFixed D.input D.length D.words D.limit body price K x.sh.base x.plan
      x.sh.fa x.sh.fb mem := by
  obtain ⟨n,t,r,h,g,q⟩ := boot
  exact ⟨_,_,r,h,zero_returned zero q,g⟩

end Stage
end Word3.Probe.Link.Launch
