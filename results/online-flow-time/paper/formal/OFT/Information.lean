module

public import OFT.Attempts
public import OFT.Uniform

/-! A common policy domain. Input carries the realized instance plus
the potential public fields. Only the selected information is observable.
One policy ranges over all finite label types and arrival plans. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory
open scoped Classical ENNReal

structure Input (ι : Type) extends Instance ι where
  name : ι ↪ ℕ
  table : ι → Gaps
  estimate : ι → ℝ

inductive Info
  | lists (advance : Bool)
  | operations (estimate : Bool)

structure Problem where
  slot : Bool
  info : Info
  accepts : {ι : Type} → Input ι → Prop

variable {ι : Type} {I J : Input ι} {A B : Run ι} {t : ℝ}

def Published (advance : Bool) (I J : Input ι) (t : ℝ) := ∀ i,
  advance = true ∨ I.r i < t ∨ J.r i < t → I.r i = J.r i ∧ I.table i = J.table i

def Reports (A B : Run ι) (t : ℝ) := ∀ i,
  (0 < A.C i ∧ A.C i < t) ∨ (0 < B.C i ∧ B.C i < t) → A.C i = B.C i

def opSignal (I : Input ι) (A : Run ι) (v : ℝ) (i : ι) : Option (ℝ × Option Cursor) :=
  if I.r i ≤ v then
    some (I.r i, if A.C i = 0 ∨ v < A.C i then some (Cursor.current (I.g i) (A.y i v)) else none)
  else none

def External (kind : Info) (I J : Input ι) (A B : Run ι) (t : ℝ) : Prop :=
  match kind with
  | .lists early => Published early I J t ∧ Reports A B t
  | .operations est =>
    (est = true → ∀ i, I.r i < t → I.estimate i = J.estimate i) ∧
    (∀ v, v < t → ∀ i, opSignal I A v i = opSignal J B v i)

theorem Reports.of_feedback (h : SameFeedback A B t) : Reports A B t :=
  fun i hi => h i (hi.imp And.right And.right)

theorem Reports.feedback (h : Reports A B t) (a : A.ends) (b : B.ends) :
    SameFeedback A B t := fun i hi =>
  h i (hi.imp (fun e => ⟨a i,e⟩) (fun e => ⟨b i,e⟩))

theorem opSignal_eq (I : Input ι) (a : A.ends) (v : ℝ) (i : ι) :
    opSignal I A v i = signal I.toInstance A v i := by
  simp only [opSignal,signal,ne_of_gt (a i),false_or]

theorem External.operations {est : Bool} (h : External (.operations est) I J A B t)
    (a : A.ends) (b : B.ends) : SameSignals I.toInstance J.toInstance A B t := by
  intro v hv i
  rw [←opSignal_eq I a,←opSignal_eq J b]
  exact h.2 v hv i

def Shown (kind : Info) (I : Input ι) (t : ℝ) (i : ι) :=
  kind = Info.lists true ∨ I.r i < t

def ReportPair (A : Run ι) {κ : Type} (B : Run κ) (t : ℝ) (i : ι) (j : κ) :=
  (0 < A.C i ∧ A.C i < t) ∨ (0 < B.C j ∧ B.C j < t) → A.C i = B.C j

structure MatchJob {κ : Type} (kind : Info) (I : Input ι) (J : Input κ)
    (A : Run ι) (B : Run κ) (t : ℝ) (i : ι) (j : κ) : Prop where
  name : I.name i = J.name j
  release : I.r i = J.r j
  done : ReportPair A B t i j
  data : match kind with
    | .lists _ => I.table i = J.table j
    | .operations est => (est = true → I.estimate i = J.estimate j) ∧
      ∀ v, v < t → opSignal I A v i = opSignal J B v j

/-- Equality of external histories across arbitrary job counts. Every
announced ID must match on the other side, in both directions. -/
structure Aligned {κ : Type} (kind : Info) (I : Input ι) (J : Input κ)
    (A : Run ι) (B : Run κ) (t : ℝ) : Prop where
  forth : ∀ i, Shown kind I t i → ∃ j, MatchJob kind I J A B t i j
  back : ∀ j, Shown kind J t j → ∃ i, MatchJob kind I J A B t i j

theorem aligned_lists (hn : I.name = J.name) (early : Bool)
    (h : Published early I J t) (hf : SameFeedback A B t) :
    Aligned (.lists early) I J A B t := by
  have hh (i : ι) (hp : early = true ∨ I.r i < t ∨ J.r i < t) :
      MatchJob (.lists early) I J A B t i i :=
    ⟨by rw [hn],(h i hp).1,Reports.of_feedback hf i,(h i hp).2⟩
  refine ⟨fun i hi => ⟨i,hh i ?_⟩,fun i hi => ⟨i,hh i ?_⟩⟩
  · simp only [Shown,Info.lists.injEq] at hi;tauto
  · simp only [Shown,Info.lists.injEq] at hi;tauto

structure Policy where
  run : {ι : Type} → [Fintype ι] → Input ι → Run ι

/-- For a lower bound we allow general continuous time sharing in
real time. Upper witnesses separately certify serial execution. -/
structure Admissible (K : Problem) (P : Policy) : Prop where
  legal : ∀ {ι : Type} [Fintype ι] (I : Input ι), K.accepts I →
    Attempt K.slot I.r I.p (P.run I)
  online : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (I : Input ι) (J : Input κ),
    K.accepts I → K.accepts J → ∀ t, Aligned K.info I J (P.run I) (P.run J) t →
      MatchY I.name J.name (P.run I) (P.run J) t

def Policy.Serial (K : Problem) (P : Policy) :=
  ∀ {ι : Type} [Fintype ι] (I : Input ι), K.accepts I → (P.run I).Serial

/-- The tape is sampled once. The law does not depend on the input,
and each fixed tape specifies a single causal policy. -/
structure Randomized (K : Problem) where
  Ω : Type*
  [space : MeasurableSpace Ω]
  ν : Measure Ω
  [prob : IsProbabilityMeasure ν]
  alg : Ω → Policy
  valid : ∀ w, Admissible K (alg w)
  cost : ∀ {ι : Type} [Fintype ι] (I : Input ι), K.accepts I →
    Measurable (fun w => ((alg w).run I).eFlow I.r)

attribute [instance] Randomized.space Randomized.prob

variable [Fintype ι] {K : Problem} {P : Policy}

def Randomized.mean (Z : Randomized K) (I : Input ι) :=
  ∫⁻ w, ((Z.alg w).run I).eFlow I.r ∂Z.ν

universe u

def deterministic (h : Admissible K P) : Randomized.{u} K where
  Ω := PUnit.{u+1}
  space := ⊤
  ν := Measure.dirac PUnit.unit
  prob := inferInstance
  alg _ := P
  valid _ := h
  cost _ _ := measurable_const

theorem deterministic_mean (h : Admissible K P) (I : Input ι) :
    (deterministic h).mean I = (P.run I).eFlow I.r := by
  change (∫⁻ _w, (P.run I).eFlow I.r ∂(deterministic h).ν) = _
  rw [lintegral_const,measure_univ,mul_one]

end OFT
