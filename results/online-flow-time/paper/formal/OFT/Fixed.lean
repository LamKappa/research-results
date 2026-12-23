module

public import OFT.FIFOCharge
public import OFT.Families

/-! Exact fixed-list ratios. A common-list game fixes the list across
the entire class, not just inside one input. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u
variable {g : Gaps} {slot : Bool}

def fixedClass (g : Gaps) : MenuClass := fun M => M.Common g
def fixed (slot early : Bool) (g : Gaps) := lists slot early (fixedClass g)
def Exact (K : Problem) (x : ℝ) :=
  randCR.{u} K = ENNReal.ofReal x ∧ detCR K = ENNReal.ofReal x

theorem exact_of {K : Problem} {x : ℝ} (hl : ENNReal.ofReal x ≤ randCR.{u} K)
    (hu : detCR K ≤ ENNReal.ofReal x) : Exact.{u} K x :=
  ⟨le_antisymm ((rand_le_det _).trans hu) hl,
    le_antisymm hu (hl.trans (rand_le_det _))⟩

theorem fixed_lower (pg : Positive g) (ng : g ≠ []) (ig : slot = true → Integral g)
    (early : Bool) : ENNReal.ofReal (strength g) ≤ randCR.{u} (fixed slot early g) := by
  apply rand_lower
  intro C hc h Z
  obtain ⟨ι,ft,M,hv,hcom,hd⟩ := common_lower.{u} pg ng ig (strength_term g) h
  exact Menu.refutes Z hc hv hd (Menu.lists_interpret early hv (F:=fixedClass g) hcom)

theorem fixed_fifo {a : ℝ} (pg : Positive (a::g)) (slot early : Bool) :
    detCR (fixed slot early (a::g)) ≤ ENNReal.ofReal ((a::g).sum/a) := by
  refine fifo_ratio (Positive.cons_iff.mp pg).1 (Entry.first.bounds pg).2 ?_
  intro ι M _ he i z hz
  rw [he i] at hz
  exact hz.bounds pg

/-- The first sharp family in Theorem 5. -/
theorem T5_small {a : ℝ} (pg : Positive (a::g)) (ig : slot = true → Integral (a::g))
    (hd : MaxGap (a::g) ≤ a) (early : Bool) :
    Exact.{u} (fixed slot early (a::g)) ((a::g).sum/a) := by
  refine exact_of ?_ (fixed_fifo pg slot early)
  have hm : MaxGap (a::g) = a := hd.antisymm (le_max_left ..)
  have h := rho_ge (List.prefix_refl (a::g))
  rw [hm] at h
  exact (ENNReal.ofReal_le_ofReal (h.trans (rho_le_strength pg))).trans
    (fixed_lower pg (List.cons_ne_nil _ _) ig early)

end OFT
