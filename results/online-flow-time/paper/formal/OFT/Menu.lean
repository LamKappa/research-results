module

public import OFT.Grid
public import OFT.Expect

/-! A public release plan and the full possible-size lists.
The promise of a finite competitive factor entails almost-sure finite
completion, a measurable integrable cost for each fixed input, and
causality under a common tape. All three are tested on fixed inputs. -/
@[expose] public section

noncomputable section
namespace OFT
open MeasureTheory Finset

structure Menu (ι : Type) where
  r : ι → ℝ
  g : ι → Gaps

namespace Menu
variable {ι : Type} [Fintype ι] (I : Menu ι)

def Valid (slot : Bool) : Prop :=
  ∀ i, 0 ≤ I.r i ∧ Positive (I.g i) ∧ I.g i ≠ [] ∧
    (slot = true → NatTime (I.r i) ∧ Integral (I.g i))

def Has (p : ι → ℝ) : Prop := ∀ i, Entry (I.g i) (p i)

def Common (g : Gaps) := ∀ i, I.g i = g

def Disjoint := ∀ i j, i ≠ j → ∀ x, Entry (I.g i) x → ¬ Entry (I.g j) x

/-- A hard public plan defeats even an online policy specialized to
this *entire* plan, with any probability space of independent tapes.
The output p does not depend on the tape. The offline witness must
respect the selected time model. No slot restriction is imposed on A. -/
def Hard (slot : Bool) (C : ℝ) : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : (ι → ℝ) → Ω → Run ι),
  (∀ p, I.Has p → ∀ᵐ w ∂ν, Feasible I.r p (A p w)) →
  (∀ p q, I.Has p → I.Has q → ∀ᵐ w ∂ν, ∀ t, BlindUntil (A p w) (A q w) t) →
  (∀ p, I.Has p → Integrable (fun w => (A p w).flow I.r) ν) →
  ∃ p, I.Has p ∧ ∃ B, Legal slot I.r p B ∧
    C * B.flow I.r < ∫ w, (A p w).flow I.r ∂ν

/-- One explicit finite distribution and a legal offline schedule for
each outcome suffice. A policy may have exceptional null sets depending
on the input. Only the finite support is synchronized. -/
theorem from_law {α : Type} [Fintype α] {slot : Bool} {C d : ℝ}
    (P : Law α) (p : α → ι → ℝ) (B : α → Run ι)
    (hp : ∀ a, I.Has (p a)) (hf : ∀ a, Legal slot I.r (p a) (B a))
    (gap : C * P.E (fun a => (B a).flow I.r) < d)
    (lower : ∀ A : α → Run ι, (∀ a, Feasible I.r (p a) (A a)) →
      (∀ a b t, BlindUntil (A a) (A b) t) → d ≤ P.E (fun a => (A a).flow I.r)) :
    I.Hard slot C := by
  intro Ω m ν n A ha hb hi
  have hfa : ∀ᵐ w ∂ν, ∀ a, Feasible I.r (p a) (A (p a) w) :=
    ae_all_iff.mpr (fun a => ha _ (hp a))
  have hfb : ∀ᵐ w ∂ν, ∀ a b t, BlindUntil (A (p a) w) (A (p b) w) t :=
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun b => hb _ _ (hp a) (hp b)))
  have h : ∀ᵐ w ∂ν, d ≤ P.E (fun a => (A (p a) w).flow I.r) := by
    filter_upwards [hfa,hfb] with w hw hw'
    exact lower (fun a => A (p a) w) hw hw'
  obtain ⟨a,he⟩ := P.yao (f:=fun a w => (A (p a) w).flow I.r)
    (g:=fun a => (B a).flow I.r) (fun a => hi _ (hp a)) h gap
  exact ⟨p a,hp a,B a,hf a,he⟩

end Menu

def scale (l : ℝ) (g : Gaps) := g.map (fun x => l * x)

theorem scale_sum (l : ℝ) (g : Gaps) : (scale l g).sum = l * g.sum := by
  induction g with
  | nil => simp [scale]
  | cons a g ih => simp [scale] at ih ⊢; rw [ih,mul_add]

@[simp] theorem scale_one (g : Gaps) : scale 1 g = g := by simp [scale]

theorem scale_pos {l : ℝ} {g : Gaps} (hl : 0 < l) (hg : Positive g) :
    Positive (scale l g) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact mul_pos hl (hg a ha)

theorem scale_entry {l x : ℝ} {g : Gaps} (h : Entry g x) :
    Entry (scale l g) (l*x) := by
  obtain ⟨u,v,rfl,hu,rfl⟩ := h
  exact ⟨scale l u,scale l v,List.map_append,by simpa [scale],(scale_sum ..).symm⟩

theorem unscale_entry {l x : ℝ} {g : Gaps} (h : Entry (scale l g) x) :
    ∃ z, Entry g z ∧ x = l*z := by
  obtain ⟨u,v,e,hu,rfl⟩ := h
  have eu : scale l (g.take u.length) = u := by
    have eq := congrArg (List.take u.length) e
    simpa [scale,List.map_take] using eq
  exact ⟨_,⟨g.take u.length,g.drop u.length,(List.take_append_drop ..).symm,by
    intro hn;rw [hn] at eu;exact hu eu.symm,rfl⟩,by rw [←scale_sum,eu]⟩

end OFT
