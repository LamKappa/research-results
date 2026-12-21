import Word3.LinkLoaded

/-! One common reservation accommodates both the already charged dense
program and the pass that updates its output in place. Addresses are
bounded from the pre-existing input layout and the static prefix K. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1700
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W U κ k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

open Word3.Setup
variable {w : ℕ} {x : Prepare.Data T w} {q : Carry.Pattern (Scale.internal κ x.n)}
    {D : Device} {mem source : Store} {K j i : ℕ}

def reserve (J : Job p rankOrder) (K z : ℕ) :=
  K+J.x.c*p^J.h+z^26604804

structure Dock (A : Platform T W U) (x : Prepare.Data T w)
    (q : Carry.Pattern (Scale.internal κ x.n)) (D : Device) (K base : ℕ) : Prop where
  size : Size x q W
  fit : (job x q).Fits D.words D.limit
  min : A.need ≤ K
  small : K ≤ x.n
  width : (x.n+2)^A.degree K ≤ D.limit
  space : base+reserve (job x q) K x.z ≤ D.words

namespace Dock
variable {A : Platform T W U} {base loc v h l phase : ℕ} {f g : ℤ → ℤ}

variable (r : Dock A x q D K base)
include r

theorem prefix_short : K ≤ (x.n+2)^W := by
  have h := r.size.pos
  exact r.small.trans ((Nat.le_add_right _ _).trans (Nat.le_self_pow (by omega) _))

theorem height : (job x q).H ≤ (job x q).tmp := by
  have reg := r.fit.regions (job_valid x q)
  have := reg.order
  have := reg.digitsAddr
  have := reg.height
  omega

def task (hv : v ≤ (job x q).t) (hj : j < (job x q).H) : Task p m W :=
  ⟨job x q,K,v,j,job_valid x q,rfl,r.height,hj,r.size.blocks,hv,r.size.tmp⟩

def sheet (band : Band (job x q) W U loc base f g)
    (hv : v ≤ (job x q).t) (hj : j < (job x q).H) : Sheet p m W U :=
  ⟨r.task hv hj,loc,base,f,g,band.left,band.right,band.low,band.high,band.short⟩

theorem room : base+K+x.z^26604804 ≤ D.words := by
  rw [Nat.add_assoc]
  exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right _ _) _) _).trans r.space

theorem at_stage (s : Stage T W U) (b : s.sh.base=base) (e : s.dense.z=x.z) :
    s.sh.base+K+s.dense.z^26604804 ≤ D.words := by
  rw [b,e]
  exact r.room

theorem correction_word : (x.n+2)^Page.word A.correction K ≤ D.limit :=
  (raised (size_two _) (by unfold Platform.degree;omega : Page.word A.correction K ≤ A.degree K)).trans r.width

end Dock
end Word3.Probe.Link.Launch

