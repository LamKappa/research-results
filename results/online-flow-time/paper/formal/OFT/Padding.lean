module

public import OFT.Quarter

/-! Zero-length padding in the original integer operation model.
Filtering prior disclosed operations and keeping the active positive
one commutes with service and does not require the unrevealed suffix. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

def skipZero (g : Gaps) := g.filter (fun x => decide (0 < x))

theorem skip_positive (g : Gaps) : Positive (skipZero g) :=
  fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2

theorem skip_integral {g : Gaps} (p : Integral g) : Integral (skipZero g) :=
  fun x hx => p x (List.mem_filter.mp hx).1

theorem skip_sum {g : Gaps} (p : Integral g) : (skipZero g).sum = g.sum := by
  induction g with
  | nil => rfl
  | cons d g ih =>
    have h := ih fun x hx => p x (List.mem_cons_of_mem _ hx)
    by_cases hd : 0 < d
    · simp [skipZero,hd] at h ⊢;exact h
    have he : d = 0 := le_antisymm (le_of_not_gt hd) (NatTime.nn (p d (by simp)))
    subst d
    simpa [skipZero] using h

theorem skip_len (g : Gaps) : (skipZero g).length ≤ g.length := List.length_filter_le ..

theorem Cursor.skip {g : Gaps} {x : ℝ} {a : Cursor} (p : Integral g) (h : a.Fits g x) :
    current (skipZero g) x = ⟨skipZero a.pre,a.d⟩ := by
  apply Fits.current_eq (skip_positive _)
  have hpre : Integral a.pre := fun z hz => p z (h.exposed.subset (List.mem_append_left _ hz))
  have hd : 0 < a.d := by
    have hh := h.hi
    rw [stop_eq] at hh
    linarith [h.lo]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨v,he⟩ := h.exposed
    refine ⟨skipZero v,?_⟩
    rw [←he]
    simp [seen,skipZero,hd]
  · change (skipZero a.pre).sum ≤ x
    rw [skip_sum hpre];exact h.lo
  · simpa [stop_eq,skip_sum hpre] using h.hi

theorem raw_fits {g : Gaps} (p : Integral g) {x : ℝ} (hx : 0 ≤ x) (hh : x < g.sum) :
    ∃ a, Cursor.Fits a g x := by
  induction g generalizing x with
  | nil => simp at hh;linarith
  | cons d g ih =>
    rw [List.sum_cons] at hh
    by_cases h : x < d
    · exact ⟨⟨[],d⟩,List.prefix_append [d] g,by simp [hx],by simpa using h⟩
    obtain ⟨a,ha⟩ := ih (fun z hz => p z (List.mem_cons_of_mem _ hz)) (x:=x-d)
      (by linarith) (by linarith)
    refine ⟨⟨d::a.pre,a.d⟩,?_,?_,?_⟩
    · obtain ⟨v,e⟩ := ha.exposed
      exact ⟨v,by simp [Cursor.seen] at e ⊢;exact e⟩
    · simp only [List.sum_cons];linarith [ha.lo]
    · have hh' := ha.hi
      simp only [Cursor.stop_eq,List.sum_cons] at hh' ⊢
      linarith

structure Padded (ι : Type) where
  r : ι → ℝ
  g : ι → Gaps
  rn : ∀ i, NatTime (r i)
  int : ∀ i, Integral (g i)
  pos : ∀ i, 0 < (g i).sum

namespace Padded
variable {ι : Type} [Fintype ι] (I : Padded ι)

def p (i : ι) := (I.g i).sum

def chain : Instance ι where
  r := I.r
  g i := skipZero (I.g i)
  rn i := (I.rn i).nn
  pos i := skip_positive _
  ne i := by
    intro he
    have h := skip_sum (I.int i)
    rw [he,List.sum_nil] at h
    exact (I.pos i).ne h

omit [Fintype ι] in
theorem same_size : I.chain.p = I.p := funext fun i => skip_sum (I.int i)

omit [Fintype ι] in
theorem grid : I.chain.Grid := fun i => ⟨I.rn i,skip_integral (I.int i)⟩

def run := stackRun I.chain 2

/-- Identical raw disclosure records. No service amount or action
equality is assumed. A completed operation of size zero costs no time. -/
def Same (J : Padded ι) (t : ℝ) := ∀ v, v < t → ∀ i,
  (I.r i ≤ v ↔ J.r i ≤ v) ∧ (I.r i ≤ v → I.r i = J.r i ∧
    (v < I.run.C i ↔ v < J.run.C i) ∧ (v < I.run.C i → ∃ a : Cursor,
      a.Fits (I.g i) (I.run.y i v) ∧ a.Fits (J.g i) (J.run.y i v)))

theorem same_signal (J : Padded ι) (t : ℝ) (h : I.Same J t) :
    SameSignals I.chain J.chain I.run J.run t := by
  intro v hv i
  obtain ⟨hr,he⟩ := h v hv i
  unfold signal
  change (if I.r i ≤ v then _ else _) = (if J.r i ≤ v then _ else _)
  by_cases hi : I.r i ≤ v
  · obtain ⟨he,hc,hf⟩ := he hi
    rw [ite_eq_left hi,ite_eq_left (hr.mp hi)]
    by_cases h' : v < I.run.C i
    · obtain ⟨a,ha,hb⟩ := hf h'
      simp only [ite_eq_left h',ite_eq_left (hc.mp h')]
      change some (I.r i,some (Cursor.current (skipZero (I.g i)) _)) =
        some (J.r i,some (Cursor.current (skipZero (J.g i)) _))
      rw [he,Cursor.skip (I.int i) ha,Cursor.skip (J.int i) hb]
    · rw [ite_eq_right h',ite_eq_right (mt hc.mpr h')]
      exact congrArg (fun r => some (r,none)) he
  · rw [ite_eq_right hi,ite_eq_right (mt hr.mpr hi)]

/-- Direct O(m) guarantee in slots with nonnegative integer operations,
no estimate and no announced bound m. -/
theorem ESA_slots :
    Legal true I.r I.p I.run ∧
    (∀ J t, I.Same J t → ∀ i, I.run.y i t = J.run.y i t) ∧
    ∀ m : ℕ, (∀ i, (I.g i).length ≤ m) → ∀ B, Legal true I.r I.p B →
      I.run.flow I.r ≤ 24*(1+(m:ℝ))*B.flow I.r := by
  have he := no_estimate_slots I.chain I.grid
  refine ⟨?_,fun J t h => he.2.1 J.chain t (I.same_signal J t h),?_⟩
  · rw [←I.same_size];exact he.1
  · intro m hm B hb
    rw [←I.same_size] at hb
    exact he.2.2 m (fun i => (skip_len _).trans (hm i)) B hb

end Padded
end OFT
