import Word3.LinkInvoke
import Word3.EmitRun
import Word3.PrepareBounds
import Word3.Given
import Word3.RankWeighted

/-! Instantiating the dense program, both probes and the signed
writer. The context exponent W will be chosen from the immutable input
layout before any of the programs are compiled. -/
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

open Rank.Deploy Word3.Setup
variable {w : ℕ} {x : Prepare.Data T w} {q : Carry.Pattern (Scale.internal κ x.n)}
    {D : Device} {mem source : Store} {K j i : ℕ}

theorem equipped (T : Routes.Kit κ p m k) (W U : ℕ) :
    Nonempty (Platform T W U) := by
  obtain ⟨emit⟩ := Emission.make T W U
  obtain ⟨write⟩ := Page.compile T.block W U T.ready
  exact ⟨emit,write⟩

structure Library (T : Routes.Kit κ p m k) (W : ℕ) where
  calls : Platform T W 0
  warm : Task.Engine T.block W false T.ready
  probe : Task.Engine T.block W true T.ready

theorem library (T : Routes.Kit κ p m k) (W : ℕ) :
    Nonempty (Library T W) := by
  obtain ⟨calls⟩ := equipped T W 0
  obtain ⟨a⟩ := Task.compile T.block W false T.ready
  obtain ⟨b⟩ := Task.compile T.block W true T.ready
  exact ⟨calls,a,b⟩

def events (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) :=
  reports T.block x.copies x.inst (Scale.base κ) (x.n^κ) q

def rawDegree (κ p : ℕ) [Fact p.Prime] :=
  Rank.Raw.wordFactor p (Scale.base κ) κ (2*rankOrder)

def rawTime (p κ n : ℕ) [Fact p.Prime] :=
  Rank.Raw.statedTime p (Scale.base κ) κ (2*rankOrder) n

theorem raw_fit (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) :
    Rank.Raw.fullSpace p (job x q).dim (2*rankOrder) (job x q).total ≤ rawTime p κ x.n := by
  let J := job x q
  have valid := job_valid x q
  have h := (Rank.Raw.resources p J.b J.κ (2*rankOrder) J.d
    (n:=J.n) (N:=J.total) (J.size_rows valid)).2.1
  exact h.trans (Rank.Raw.polylog_bound p (2*rankOrder) valid.base valid.count)

theorem weight_bound (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) :
    (job x q).weights ≤ (192+rankOrder) + 100*x.n + 2*rawTime p κ x.n := by
  let J := job x q
  have h : max (Rank.Raw.slot p (2*rankOrder)+1)
      (Rank.ApplyRam.words p J.dim (2*rankOrder) J.total) ≤ rawTime p κ x.n := raw_fit x q
  have shape : J.B = 128+rankOrder+3*x.n+4*J.total+x.cells := rfl
  have size : J.total ≤ 3*x.n := J.size_rows (job_valid x q)
  have hd := x.matrix_linear
  change J.weights ≤ _
  unfold Job.weights Job.types Job.originals Job.tmp Job.positions Job.ids
  have he : J.n = x.n := rfl
  omega

structure Size (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) (W : ℕ) : Prop where
  pos : 1 ≤ W
  blocks : x.copies ≤ W*Ram.bits x.n
  address : (job x q).weights ≤ (x.n+2)^W

theorem size_exists (T : Routes.Kit κ p m k) (w : ℕ) :
    ∃ W, ∀ x : Prepare.Data T w, ∀ q, Size x q W := by
  let N := fun x : Prepare.Data T w => x.n
  have hn : Bound N N := ⟨1,fun x => by simp⟩
  have hr : Bound N (fun x => rawTime p κ x.n) :=
    ⟨rawDegree κ p,fun x => Rank.Raw.short_time _ _ _ _ _⟩
  obtain ⟨u,hu⟩ := (Prepare.read_blocks T w).short
  obtain ⟨v,hv⟩ := ((Bound.const N (192+rankOrder)).add
    ((Bound.const N 100).mul hn)).add ((Bound.const N 2).mul hr)
  refine ⟨u+v+1,fun x q => ⟨by omega,?_,?_⟩⟩
  · exact (hu x).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (weight_bound x q).trans ((hv x).trans (raised (size_two _) (by omega)))

end Word3.Probe.Link.Launch
