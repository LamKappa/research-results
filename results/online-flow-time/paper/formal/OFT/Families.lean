module

public import OFT.Main
public import OFT.Strength

/-! T3. Supremum on a nonempty family of reusable lists. There is
no finiteness assumption on its supremum or on the set of lists. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u

structure Family (slot : Bool) where
  contains : Gaps → Prop
  nonempty : ∃ g, contains g
  legal : ∀ g, contains g → Positive g ∧ g ≠ [] ∧ (slot = true → Integral g)

namespace Family
variable {slot : Bool} (F : Family slot)

def plans : MenuClass := fun M => ∀ i, F.contains (M.g i)
def game (early : Bool) := lists slot early F.plans

def R : ℝ≥0∞ := ⨆ (g : Gaps) (_ : F.contains g), ENNReal.ofReal (rho g)
def L : ℝ≥0∞ := ⨆ (g : Gaps) (_ : F.contains g), ENNReal.ofReal (strength g)

theorem rho_le {g : Gaps} (h : F.contains g) :
    ENNReal.ofReal (rho g) ≤ F.R := le_iSup₂_of_le g h le_rfl

theorem strength_le {g : Gaps} (h : F.contains g) :
    ENNReal.ofReal (strength g) ≤ F.L := le_iSup₂_of_le g h le_rfl

theorem compare : F.R ≤ F.L := by
  refine iSup_le fun g => iSup_le fun h => ?_
  exact (ENNReal.ofReal_le_ofReal (rho_le_strength (F.legal _ h).1)).trans (F.strength_le h)

theorem lower (early : Bool) : F.L ≤ randCR.{u} (F.game early) := by
  refine iSup_le fun g => iSup_le fun hg => rand_lower ?_
  intro C hc h Z
  obtain ⟨pg,ng,ig⟩ := F.legal g hg
  obtain ⟨ι,ft,M,hv,hcom,hd⟩ := common_lower.{u} pg ng ig (strength_term g) h
  have he : F.plans M := fun i => by rw [hcom i];exact hg
  exact Menu.refutes Z hc hv hd (Menu.lists_interpret early hv (F:=F.plans) he)

theorem upper (early : Bool) : stackPolicy.worst (F.game early) ≤ 24*(1+F.R) := by
  by_cases ht : F.R = ⊤
  · simp [ht]
  have h : stackPolicy.worst (F.game early) ≤ ENNReal.ofReal (24*(1+F.R.toReal)) := by
    refine lists_upper ENNReal.toReal_nonneg ?_
    intro ι M hv hm i
    refine (rho_iff (hv i).2.1 ENNReal.toReal_nonneg).mp ?_
    have he := F.rho_le (hm i)
    rw [← ENNReal.ofReal_toReal ht] at he
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp he
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,ENNReal.ofReal_toReal ht,ENNReal.ofReal_one] using h

end Family

theorem T3 {slot : Bool} (F : Family slot) (early : Bool) :
    F.R ≤ F.L ∧ F.L ≤ randCR.{u} (F.game early) ∧
    randCR.{u} (F.game early) ≤ detCR (F.game early) ∧
    detCR (F.game early) ≤ 24*(1+F.R) ∧
    Admissible (F.game early) stackPolicy ∧ stackPolicy.Serial (F.game early) := by
  have hp : Admissible (F.game early) stackPolicy := lists_admissible _
  exact ⟨F.compare,F.lower early,rand_le_det _,(det_le hp).trans (F.upper early),hp,stack_serial _⟩

def scaledClass (g : Gaps) (ε : ℝ) : MenuClass := fun M =>
  M.Disjoint ∧ ∀ i, ∃ a : ℝ, 1 ≤ a ∧ a ≤ 1+ε ∧ M.g i = scale a g

def scaledGame (g : Gaps) (ε : ℝ) (early : Bool) := lists false early (scaledClass g ε)

theorem T3_disjoint {g : Gaps} {ε : ℝ} (pg : Positive g) (ng : g ≠ [])
    (hε : 0 < ε) (early : Bool) :
    ENNReal.ofReal (strength g) ≤ randCR.{u} (scaledGame g ε early) := by
  apply rand_lower
  intro C hc h Z
  obtain ⟨ι,ft,M,hv,hs,hdis,hd⟩ := disjoint_lower.{u} pg ng hε (strength_term g) h
  have hf : scaledClass g ε M := by
    refine ⟨hdis,?_⟩
    intro i
    obtain ⟨a,ha,h⟩ := hs i
    exact ⟨a,ha,h⟩
  exact Menu.refutes Z hc hv hd (Menu.lists_interpret early hv (F:=scaledClass g ε) hf)

end OFT
