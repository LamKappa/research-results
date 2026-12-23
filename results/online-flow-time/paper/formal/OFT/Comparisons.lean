module

public import OFT.UnitChain
public import OFT.Intervals
public import OFT.Slots

/-! The parameter μ controls uncertainty on each job. The realized
distortion of the first-entry predictions can be strictly smaller. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical ENNReal
variable {ι : Type} [Fintype ι] [Nonempty ι] {m : ℕ} {μ : ℝ}

def distortion (est p : ι → ℝ) :=
  (univ.sup' univ_nonempty fun i => est i / p i) *
    (univ.sup' univ_nonempty fun i => p i / est i)

theorem list_distortion (T : ι → Table m μ) (p : ι → ℝ)
    (hp : ∀ i, Entry (T i).gaps (p i)) :
    distortion (fun i => (T i).first) p ≤ μ := by
  let est := fun i => (T i).first
  have ha (i : ι) : 0 < est i := (Positive.cons_iff.mp (T i).positive).1
  have hb (i : ι) := (hp i).bounds (T i).positive
  have hv (i : ι) := (hp i).pos (T i).positive
  have h1 : (univ.sup' univ_nonempty fun i => est i / p i) ≤ (1:ℝ) :=
    (sup'_le_iff ..).mpr fun i _ => (div_le_one (hv i)).mpr (hb i).1
  have h2 : (univ.sup' univ_nonempty fun i => p i / est i) ≤ μ :=
    (sup'_le_iff ..).mpr fun i _ => (div_le_iff₀ (ha i)).mpr ((hb i).2.trans (T i).span)
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hn : 0 ≤ (univ.sup' univ_nonempty fun i => p i / est i) :=
    (div_nonneg (hv i).le (ha i).le).trans (le_sup' (fun i => p i / est i) (mem_univ i))
  exact (mul_le_of_le_one_left hn h1).trans h2

theorem first_distortion (T : ι → Table m μ) :
    distortion (fun i => (T i).first) (fun i => (T i).first) = 1 := by
  have ha (i : ι) := (Positive.cons_iff.mp (T i).positive).1
  simp [distortion,fun i => (ha i).ne']

/-- A single online witness is chosen before all parameters and all
job sets. The same witness works with or without advance lists. -/
theorem uniform_T1 :
    ∃ P : Policy, ∀ (slot early common : Bool) (m : ℕ) (μ : ℝ), 1 ≤ m → 1 ≤ μ →
      let K := listProblem slot early common m μ
      Admissible K P ∧ P.Serial K ∧
      P.worst K ≤ ENNReal.ofReal (24*(1+min (m:ℝ) μ)) := by
  exact ⟨stackPolicy,fun slot early common m _ _ hμ =>
    ⟨lists_admissible _,stack_serial _,main_upper (m:=m) hμ slot early common⟩⟩

theorem empty_cost {α : Type} [Fintype α] [IsEmpty α] (I : Input α) (A : Run α) :
    A.eFlow I.r / ENNReal.ofReal (opt I.r I.p) = 0 := by
  have ha : A.ends := fun i => isEmptyElim i
  simp [Run.eFlow,ha,Run.flow]

end OFT
