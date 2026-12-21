import Word3.BatchRun
import Word3.LinkEngine

/-! The dense computation inside the same short-word program as the
projection selector. The caller fixes a common prefix after compilation.
That length is a control literal, never a preloaded answer. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Emission
open Probe Probe.Axes Ram Probe.Link Probe.Link.Launch
variable {κ p m k W U : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {r y : Store} {s K : ℕ}

abbrev Round (T : Routes.Kit κ p m k) (W U : ℕ) :=
  {x : Stage T W U // 12 ≤ x.task.F ∧ x.task.F ≤ (x.J.n+2)^W}

def control (x : Round T W U) := x.val.task.F
def job (x : Round T W U) := x.val.dense

def env (Z : Panel.Engine T) (W U : ℕ) : Context (Round T W U) where
  n x := x.val.J.n
  first := 10
  fence := control
  ready x D mem := x.val.Input D ∧ mem 9 = (control x:ℤ) ∧
    (job x).stop Z (control x) ≤ D.words
  stable := fun h k => ⟨h.1,(k 9 (.inl (by decide))).trans h.2.1,h.2.2⟩

theorem link (Z : Panel.Engine T) (W U : ℕ) :
    Embeds (env Z W U) (Stage.ctx T W U) Subtype.val :=
  ⟨fun _ => rfl,(by decide : 0 ≤ 10),fun _ => rfl,fun h => h.1⟩

theorem board (Z : Panel.Engine T) (W U : ℕ) :
    DenseJob.Board (env Z W U) job Z control := by
  refine ⟨(Stage.interface T W U).pull (link Z W U),(by decide : 9 ≤ 10),
    NatFast.reg _ 9 (by decide : 9 < 10) (fun g => g.2.1)
      ⟨W,fun x => x.2.2⟩,fun x => Nat.le_trans (by decide : 9 ≤ 12) x.2.1,?_,?_⟩
  · exact fun {x _ _} h => ⟨x.2.1,le_rfl,h.2.2⟩
  · intro x D s y h keep
    have h₀ : 12 ≤ control x := x.2.1
    exact ⟨h.1,(keep _ le_rfl (.inl (by omega))).trans h.2.1,h.2.2⟩

abbrev Program (Z : Panel.Engine T) (W U : ℕ) :=
  DenseJob.Bounded (env Z W U) job Z control

theorem compile (Z : Panel.Engine T) (W U : ℕ) :
    Nonempty (Program Z W U) := (board Z W U).compile

variable {Z : Panel.Engine T}

def need (P : Program Z W U) := P.first+12
def kernel (P : Program Z W U) (K : ℕ) :=
  Ram.Code.seq (.atom (.const 9 K)) P.code

def localTime (P : Program Z W U) (x : Stage T W U) :=
  16 + charge x.J.n x.dense.units P.power + 1

theorem local_run (P : Program Z W U) (x : Stage T W U)
    (hf : x.task.F=K) (hk : need P ≤ K) (hsmall : K ≤ (x.J.n+2)^W)
    (live : x.Input D) (hroom : K+x.dense.z^26604804 ≤ D.words)
    (haddr : D.words ≤ D.limit) (hwide : (x.J.n+2)^P.degree ≤ D.limit)
    (fit : Fits D.limit r) :
    Achieves D (kernel P K) r (localTime P x)
      (fun y => x.dense.Stored K y ∧ Fits D.limit y) := by
  have low : 12 ≤ K := (Nat.le_add_left ..).trans hk
  let q : Round T W U := ⟨x,by rw [hf];exact ⟨low,hsmall⟩⟩
  have cap : K ≤ D.words := (Nat.le_add_right ..).trans hroom
  have prep : Run D.input D.length D.words D.limit (.atom (.const 9 K)) r (Ram.set r 9 K) 16 :=
    .atom (show 9 < D.words by omega) (show (K:ℤ).natAbs ≤ D.limit by omega)
  have sp : x.dense.stop Z K ≤ D.words := by
    rw [DenseJob.Task.stop,DenseJob.Task.base,Nat.add_assoc]
    exact (Nat.add_le_add_left (x.dense.span Z) K).trans hroom
  have eq : control q = K := hf
  have init : Init (env Z W U) q D (Ram.set r 9 K) P.first P.degree :=
    ⟨⟨live,(set_same ..).trans (congrArg Nat.cast eq.symm),
      by rw [eq];exact sp⟩, (show P.first ≤ control q by unfold need at hk;omega),
     eq.le.trans cap,haddr,hwide,prep.safe fit⟩
  obtain ⟨y,t,run,time,safe,h,_⟩ := P.run init
  rw [eq] at h
  refine ⟨y,_,.seq prep run,?_,h,safe⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left time _) _

end Word3.Emission
