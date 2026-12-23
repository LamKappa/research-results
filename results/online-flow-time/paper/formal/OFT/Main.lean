module

public import OFT.Transfer

/-! Theorem 1. All quantifiers over m and μ are outside the same
deterministic policy. The hard public plan is fixed before the law
of the policy tapes is used. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u

def tables (m : ℕ) (μ : ℝ) (common : Bool) : MenuClass := fun M =>
  M.Bounded m μ ∧ (common = true → ∃ g, M.Common g)

def listProblem (slot early common : Bool) (m : ℕ) (μ : ℝ) :=
  lists slot early (tables m μ common)

theorem main_lower {m : ℕ} {μ : ℝ} (hm : 1 ≤ m) (hμ : 1 ≤ μ)
    (slot early common : Bool) :
    ENNReal.ofReal (min (m:ℝ) μ) ≤ randCR.{u} (listProblem slot early common m μ) := by
  apply rand_lower
  intro C hc h Z
  obtain ⟨t,_,ι,ft,M,hv,hb,hcom,hd⟩ := joint_lower.{u} hm hμ h slot
  have hf : tables m μ common M := ⟨hb,fun _ => ⟨t.gaps,hcom⟩⟩
  exact Menu.refutes Z hc hv hd (Menu.lists_interpret early hv (F:=tables m μ common) hf)

theorem main_upper {m : ℕ} {μ : ℝ} (hμ : 1 ≤ μ)
    (slot early common : Bool) :
    stackPolicy.worst (listProblem slot early common m μ) ≤
      ENNReal.ofReal (24*(1 + min (m:ℝ) μ)) := by
  have hn : 0 ≤ min (m:ℝ) μ := le_min (Nat.cast_nonneg _) (by linarith)
  refine lists_upper hn ?_
  intro ι M _ h i
  obtain ⟨t,he⟩ := h.1 i
  rw [he]
  exact t.prefix hμ

/-- Taking early and common both true specializes the lower bound
to one announced list and release plan per instance. Taking both false
gives the full job-specific online class. The upper witness is the
same in all four cases, independent of both numerical parameters. -/
theorem T1 {m : ℕ} {μ : ℝ} (hm : 1 ≤ m) (hμ : 1 ≤ μ) (slot early common : Bool) :
    let K := listProblem slot early common m μ
    let s := min (m:ℝ) μ
    ENNReal.ofReal s ≤ randCR.{u} K ∧ randCR.{u} K ≤ detCR K ∧
    detCR K ≤ ENNReal.ofReal (24*(1+s)) ∧
    Admissible K stackPolicy ∧ stackPolicy.Serial K ∧
    stackPolicy.worst K ≤ ENNReal.ofReal (24*(1+s)) := by
  let K := listProblem slot early common m μ
  have ha : Admissible K stackPolicy := lists_admissible _
  have hu := main_upper (m:=m) hμ slot early common
  exact ⟨main_lower hm hμ slot early common,rand_le_det K,
    (det_le ha).trans hu,ha,stack_serial K,hu⟩

end OFT
