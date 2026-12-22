import RP.SF167.WideRefund
import RP.SF167.TierPhysical
namespace R67.Net
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {V E D R : Type} [Fintype V] [DecidableEq E]
    {g : Net V E D} {P F G : Finset E} {s : E → Mask D} {Z : R → Stamp V}
    {A T U : Finset R} {part : R → Finset E} {m : R → ℚ}
    {lead : Finset V → Mask D}


def chosenMark (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (lead : Finset V → Mask D) := F.filter fun e => s e = lead (g.owner P F e)

structure Many (g : Net V E D) (P F : Finset E) (s : E → Mask D) (Z : R → Stamp V)
    (T : Finset R) (part : R → Finset E) (m : R → ℚ)
    (lead : Finset V → Mask D) : Prop where
  real : ∀ j ∈ T, ∀ e ∈ part j, e ∈ F ∧ g.jump (Z j).cut e ≠ 0
  has : ∀ j ∈ T, (part j).Nonempty
  uniq : ∀ j ∈ T, Set.InjOn (g.owner P F) (part j)
  earn : ∀ j ∈ T, m j ≤ 4*Wide.rate (g.chosenMark P F s lead) part j
  matchRow : ∀ j ∈ T, Wide.whole s part j = g.sig (Z j).cut

def alive (T : Finset R) (part : R → Finset E) (G : Finset E) (s : E → Mask D) :=
  T.filter fun i => ∀ e ∈ part i, shortRow s G e ≠ 0

def coreParts (F G : Finset E) (s : E → Mask D) (part : R → Finset E) :=
  fun i => (part i).image (reprOf F (shortRow s G))

namespace Many
variable [DecidableEq V]
variable (c : g.Many P F s Z T part m lead)
include c

omit [DecidableEq V] in
theorem mono (ht : U ⊆ T) : g.Many P F s Z U part m lead :=
  ⟨fun _ h => c.real _ (ht h),fun _ h => c.has _ (ht h),
   fun _ h => c.uniq _ (ht h),fun _ h => c.earn _ (ht h),fun _ h => c.matchRow _ (ht h)⟩

omit [DecidableEq V] in
theorem cap (j : R) (hj : j ∈ T) : m j ≤ 4 := by
  apply (c.earn j hj).trans
  exact mul_le_of_le_one_right (by norm_num) (Wide.rate_good _ _ _).2

omit [DecidableEq V] in
theorem vanished {i : R} (hi : i ∈ T) (hz : i ∉ alive T part G s) :
    ∃ e ∈ zone F s (rows s G), g.jump (Z i).cut e ≠ 0 := by
  have h1 : ¬∀ e ∈ part i, shortRow s G e ≠ 0 := fun h => hz (mem_filter.mpr ⟨hi,h⟩)
  push Not at h1
  obtain ⟨e,he,h⟩ := h1
  exact ⟨e,zone_in.mpr ⟨(c.real _ hi _ he).1,zero_class.mp h⟩,(c.real _ hi _ he).2⟩

theorem mapped (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {j : R} (hj : j ∈ alive T part G s) {e : E} (he : e ∈ part j) :
    let q := reprOf F (shortRow s G) e
    q ∈ reps F (shortRow s G) ∧ g.owner P F q = g.owner P F e ∧
      (e ∈ g.chosenMark P F s lead → q ∈ g.markedReps P F G s lead) := by
  intro q
  obtain ⟨ht,ha⟩ := mem_filter.mp hj
  have hs := (c.real _ ht e he).1
  obtain ⟨hp,hq,hb⟩ := token (lead:=lead) h hr hg hs (ha e he)
  refine ⟨hq,hp,?_⟩
  intro hm
  by_contra hn
  change reprOf F (shortRow s G) e ∉ _ at hn
  unfold hitWord at hb
  rw [ite_eq_left (mem_filter.mp hm).2,ite_eq_right hn] at hb
  exact (not_lt_of_ge hb) zero_lt_one

theorem active (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {j : R} (hj : j ∈ alive T part G s) :
    Set.InjOn (g.owner P F) (coreParts F G s part j) := by
  intro x hx y hy he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  rw [(c.mapped h hr hg hj hi).2.1,(c.mapped h hr hg hj hk).2.1] at he
  exact congrArg _ (c.uniq _ (mem_filter.mp hj).1 hi hk he)

theorem live_fee (h : g.Minimal P F) (hr : g.Routing P F s) (hg : G ⊆ F)
    {j : R} (hj : j ∈ alive T part G s) :
    m j ≤ 4*Wide.rate (g.markedReps P F G s lead) (coreParts F G s part) j := by
  have hu : coreParts F G s part j \ g.markedReps P F G s lead ⊆
        (part j \ g.chosenMark P F s lead).image (reprOf F (shortRow s G)) := by
    intro x hx
    obtain ⟨he,hn⟩ := mem_sdiff.mp hx
    obtain ⟨e,hh,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨e,mem_sdiff.mpr ⟨hh,fun hs => hn ((c.mapped h hr hg hj hh).2.2 hs)⟩,rfl⟩
  have h1 := (card_le_card hu).trans card_image_le
  apply (c.earn j (mem_filter.mp hj).1).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold Wide.rate
  apply div_le_div_of_nonneg_left (by norm_num) (by unfold Wide.factor;positivity)
  exact_mod_cast (show Wide.factor (g.markedReps P F G s lead) (coreParts F G s part) j ≤
    Wide.factor (g.chosenMark P F s lead) part j by unfold Wide.factor; omega)

end Many
end
end R67.Net
