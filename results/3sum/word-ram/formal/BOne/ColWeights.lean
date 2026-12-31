import BOne.ColPrimary

/- Adapted from Word3/ColumnWeights.lean, W1. B1 parameter and address specialization. -/

/-!
Monomial-weight reads at a runtime ordinal. The input column and the
signed weight column are the original ones. The two dictionaries group
ones and signed integer weights separately. The result at a key is
exactly the input used by the signed probe calculation.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram

variable {X Y : Type} {C : Context X} {E : Context Y} {κ p m a g : ℕ} [Fact p.Prime]
    {kit : BOne.Setup.Rig κ p m a} {l r : X → ℕ} {key : Y → ℤ}

private theorem transport {κ K n u t : ℕ} (he : n = u)
    (F : (n : ℕ) → Job (BOne.Dims.internal κ n + 1) → ℤ)
    (h : t < (schedule (BOne.Dims.internal κ n+1) K).length)
    (k : t < (schedule (BOne.Dims.internal κ u+1) K).length) :
    F n (pick κ K n ⟨t,h⟩) = F u (pick κ K u ⟨t,k⟩) := by
  cases he; rfl

namespace Batch
variable (A : Batch C kit g) {π : Y → Ord C κ p}

def fa (j : Ord C κ p) :=
  left (A.inst j.1.1) (BOne.Dims.base κ) (C.n j.1.1^κ) (job j)

def fb (j : Ord C κ p) :=
  right (A.inst j.1.1) (BOne.Dims.base κ) (C.n j.1.1^κ) (job j)

theorem leftFast (hc : Source.Sums C κ (fun x => (A.inst x).A) (fun _ _ => 1) l)
    (hw : Source.Sums C κ (fun x => (A.inst x).A) (fun x => (A.inst x).f) r)
    (e : Embeds E A.stage π) (ha : Fast E key)
    (hk : ∀ y, (key y).natAbs ≤ C.n (π y).1.1 ^ κ) :
    Fast E (fun y => A.fa (π y) (key y)) := by
  have g₀ := A.inside.chain e
  have c₀ := Source.read_sum hc g₀ ha hk 0 (fun _ _ => by simp)
  have w₀ := Source.read_sum hw g₀ ha hk g (fun x => (A.raw.valid x).weightsA)
  have hs : ∀ y, (key y).natAbs ≤ E.n y ^ κ := fun y => by rw [g₀.n];exact hk y
  have ht : ∀ y, (π y).1.2.val < (schedule (BOne.Dims.internal κ (E.n y)+1) (capacity p)).length :=
    fun y => by rw [g₀.n];exact (π y).1.2.isLt
  have h := fast_left (A.raw.pull g₀) ha hs c₀ w₀ (e.nat A.indexFast) ht
  apply h.change
  intro y
  exact transport (κ:=κ) (K:=capacity p) (g₀.n y)
    (fun n job => left (A.inst (π y).1.1) (BOne.Dims.base κ) (n^κ) job (key y))
    (ht y) (π y).1.2.isLt

theorem rightFast (hc : Source.Sums C κ (fun x => (A.inst x).B) (fun _ _ => 1) l)
    (hw : Source.Sums C κ (fun x => (A.inst x).B) (fun x => (A.inst x).g) r)
    (e : Embeds E A.stage π) (ha : Fast E key)
    (hk : ∀ y, (key y).natAbs ≤ C.n (π y).1.1 ^ κ) :
    Fast E (fun y => A.fb (π y) (key y)) := by
  have g₀ := A.inside.chain e
  have c₀ := Source.read_sum hc g₀ ha hk 0 (fun _ _ => by simp)
  have w₀ := Source.read_sum hw g₀ ha hk g (fun x => (A.raw.valid x).weightsB)
  have hs : ∀ y, (key y).natAbs ≤ E.n y ^ κ := fun y => by rw [g₀.n];exact hk y
  have ht : ∀ y, (π y).1.2.val < (schedule (BOne.Dims.internal κ (E.n y)+1) (capacity p)).length :=
    fun y => by rw [g₀.n];exact (π y).1.2.isLt
  have h := fast_right (A.raw.pull g₀) ha hs c₀ w₀ (e.nat A.indexFast) ht
  apply h.change
  intro y
  exact transport (κ:=κ) (K:=capacity p) (g₀.n y)
    (fun n job => right (A.inst (π y).1.1) (BOne.Dims.base κ) (n^κ) job (key y))
    (ht y) (π y).1.2.isLt

theorem localA (hc : Source.Sums C κ (fun x => (A.inst x).A) (fun _ _ => 1) l)
    (hw : Source.Sums C κ (fun x => (A.inst x).A) (fun x => (A.inst x).f) r) :
    Fill.Local A.stage (fun j => (A.inst j.1.1).a)
      (fun j i => A.fa j ((A.inst j.1.1).A i)) := by
  intro Y E π e i hi
  exact A.leftFast hc hw e (A.raw.colA (A.inside.chain e) i hi)
    (fun y => (A.raw.valid _).valuesA _)

theorem localB (hc : Source.Sums C κ (fun x => (A.inst x).B) (fun _ _ => 1) l)
    (hw : Source.Sums C κ (fun x => (A.inst x).B) (fun x => (A.inst x).g) r) :
    Fill.Local A.stage (fun j => (A.inst j.1.1).b)
      (fun j i => A.fb j ((A.inst j.1.1).B i)) := by
  intro Y E π e i hi
  exact A.rightFast hc hw e (A.raw.colB (A.inside.chain e) i hi)
    (fun y => (A.raw.valid _).valuesB _)

end Batch
end BOne.Bins
