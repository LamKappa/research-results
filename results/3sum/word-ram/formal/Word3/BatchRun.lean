import Word3.BatchKeep

/-! One deterministic code tree for the complete initial matrix. -/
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

theorem scale_charge {n a j d f : ℕ} (h : a ≤ f*j) :
    charge n a d ≤ charge n j (f+1+d) := by
  have inc : a+1 ≤ (j+1)*(f+1) := by
    rw [Nat.succ_mul j,Nat.mul_succ j,Nat.mul_comm j];omega
  have mul := inc.trans (Nat.mul_le_mul_left _ (fixed (bits_two n) (f+1)))
  unfold charge
  rw [pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ mul

namespace Task
variable (q : Task T w)

def units := q.z^29369640
private theorem raise_rate {z a t i j : ℕ} (h : t ≤ a*z^i) (hz : 0 < z) (e : i ≤ j) :
    t ≤ a*z^j := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz e))

theorem pay (U : Panel.Engine T) : q.bill U ≤ rate U * q.units := by
  have h := raise_rate (q.cost_bound U) q.grid.pos (by decide : 29369633 ≤ 29369640)
  exact h

def Stored (o : ℕ) (m : Store) :=
  ∀ c ∈ q.data.target, ∀ g f, m (o+q.location c g f) = q.result (c,g,f)

theorem expose {o : ℕ} (h : q.stored o 0 y) : q.Stored o y :=
  fun _ hc g f => q.assigned h hc g f

theorem strength {o : ℕ} (h : q.Stored o y) :
    Link.Held (q.array.shift o) (q.mag,q.result) y := by
  refine ⟨?_,?_⟩
  · rintro ⟨a,g,f⟩ ha
    exact h a ha g f
  · rintro ⟨a,g,f⟩ _
    exact q.magnitude a g f

end Task

structure Bounded (C : Context X) (Q : X → Task T w)
    (U : Panel.Engine T) (O : X → ℕ) where
  code : Ram.Code
  first : ℕ
  degree : ℕ
  power : ℕ
  run : ∀ {x D m}, Init C x D m first degree →
    Achieves D code m (charge (Q x).n (Q x).units power)
      (fun y => Fits D.limit y ∧ (Q x).Stored (O x) y ∧
        Outside C O (fun z => (Q z).stop U (O z)) x m y)

theorem Board.compile {O : X → ℕ} (b : Board C Q U O) : Nonempty (Bounded C Q U O) := by
  obtain ⟨c,s,w,r,p⟩ := b.sweep
  refine ⟨c,s,w,Task.rate U+1+r,?_⟩
  intro x D m init
  obtain ⟨y,t,run,h,_,f,g⟩ := p init
  rw [← b.size x] at h
  exact ⟨y,t,run,h.trans (scale_charge ((Q x).pay U)),run.safe init.valid,(Q x).expose g,f⟩

end Word3.DenseJob
