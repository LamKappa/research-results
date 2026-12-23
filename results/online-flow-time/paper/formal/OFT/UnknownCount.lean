module

public import OFT.Families
public import OFT.Padding

/-! Regression for the unknown-count boundary. One run can contain
extra jobs that have not yet arrived. Reindexing the common jobs by
any name-preserving map cannot change their service. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {I : Input ι} {J : Input κ}
  {P : Policy} {slot : Bool} {F : MenuClass} {t : ℝ}

theorem unseen_extension (h : Admissible (lists slot false F) P)
    (hi : (lists slot false F).accepts I) (hj : (lists slot false F).accepts J)
    (e : ι → κ) (hn : ∀ i, I.name i = J.name (e i))
    (hr : ∀ i, I.r i = J.r (e i)) (hu : ∀ j, J.r j < t → ∃ i, e i = j)
    (hg : ∀ i, I.r i < t → I.table i = J.table (e i))
    (hf : ∀ i, I.r i < t → ReportPair (P.run I) (P.run J) t i (e i)) :
    ∀ i, (P.run I).y i t = (P.run J).y (e i) t := by
  have pair (i : ι) (he : I.r i < t) :
      MatchJob (.lists false) I J (P.run I) (P.run J) t i (e i) :=
    ⟨hn i,hr i,hf i he,hg i he⟩
  have ha : Aligned (.lists false) I J (P.run I) (P.run J) t := by
    constructor
    · intro i he
      exact ⟨e i,pair i (he.resolve_left (by simp))⟩
    · intro j he
      have hl := he.resolve_left (by simp)
      obtain ⟨i,rfl⟩ := hu j hl
      exact ⟨i,pair i ((hr i).trans_lt hl)⟩
  exact fun i => h.online _ _ hi hj _ ha _ _ (hn i)

def steps (slot estimate : Bool) (m : ℕ) (μ : ℝ) : Problem :=
  ⟨slot,.operations estimate,fun I =>
    (slot = true → I.toInstance.Grid) ∧
    (∀ i, (I.g i).length ≤ m) ∧
    (estimate = true → ∀ i, 0 < I.estimate i ∧ I.estimate i ≤ I.p i ∧ I.p i ≤ μ * I.estimate i)⟩

theorem steps_admissible (slot estimate : Bool) (m : ℕ) (μ : ℝ) :
    Admissible (steps slot estimate m μ) stackPolicy := by
  constructor
  · intro ι ft I hi
    exact ((named_exec I.toInstance I.name 2).legal (slot:=slot) hi.1).attempt
  · intro ι κ ft1 ft2 I J _ _ t h
    have a := named_exec I.toInstance I.name 2
    have b := named_exec J.toInstance J.name 2
    exact uniform (dispatch 2).sound a b (named_stack_stable _ _ _) (named_stack_stable _ _ _)
      (Aligned.operation_boards (est:=estimate) h a.feasible b.feasible)

theorem steps_upper (slot estimate : Bool) (m : ℕ) (μ : ℝ) :
    stackPolicy.worst (steps slot estimate m μ) ≤ ENNReal.ofReal (24*(1+(m:ℝ))) := by
  refine worst_le (by positivity) ?_
  intro ι ft I hi
  refine ⟨(named_exec I.toInstance I.name 2).feasible,?_⟩
  rw [opt_eq I.toInstance]
  exact named_bound I.toInstance I.name (Nat.cast_nonneg m)
    (fun i => PrefixBound.of_length (hi.2.1 i)) (srpt_feasible _)

/-- Names remain fixed as m, the clock model and the number of
future releases vary. -/
theorem sequential_uniform :
    ∃ P : Policy, ∀ (slot : Bool) (m : ℕ),
      Admissible (steps slot false m 1) P ∧ P.Serial (steps slot false m 1) ∧
      P.worst (steps slot false m 1) ≤ ENNReal.ofReal (24*(1+(m:ℝ))) :=
  ⟨stackPolicy,fun slot m => ⟨steps_admissible slot false m 1,stack_serial _,steps_upper slot false m 1⟩⟩

end OFT
