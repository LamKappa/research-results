module

public import OFT.Events

/-! Prefix reachability is defined from zero. The transition relation
does not contain any bound on flow, number of pushes, or cost. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι}
  {R : Rule ι} {a : Option ι} {u v : ℝ}

def atTime (y : ι → ℝ → ℝ) (t : ℝ) : State ι := ⟨t,fun i => y i t⟩

omit [Fintype ι] in
theorem atTime_eq {y : ι → ℝ → ℝ} {t : ℝ} (h : ∀ i, y i t = s.x i) (ht : s.t = t) :
    atTime y t = s := by
  cases s;unfold atTime;congr
  · exact ht.symm
  · exact funext h

inductive Reach (I : Instance ι) (R : Rule ι) : State ι → Prop
  | init : Reach I R (State.initial ι)
  | more {s : State ι} {a : Option ι} {u : ℝ} (prior : Reach I R s)
      (step : I.Step s a u) (choose : R (I.board s) = a) : Reach I R (s.next a u)

theorem Reach.ok (e : Reach I R s) : I.OK s := by
  cases e with
  | init => exact I.start_ok
  | more _ h _ => exact h.next_ok

/-- Continuing the same run in the strict interior of an event interval
makes no difference. This is proved for each dispatcher used below. -/
def Stable (I : Instance ι) (R : Rule ι) :=
  ∀ {s : State ι} {a : Option ι} {u v : ℝ}, I.Step s a u → R (I.board s) = a →
    s.t < v → v < u → R (I.board (s.next a v)) = a

/-- A deterministic policy acts on the visible board only. -/
def Follows (I : Instance ι) (R : Rule ι) (y : ι → ℝ → ℝ) (t : ℝ) :=
  ∃ u, t < u ∧ ∀ i v, t ≤ v → v ≤ u →
    y i v = y i t + inc (R (I.board (atTime y t))) (v-t) i

/-- All prefix and execution claims for a finite run before closing it
at the final state. -/
structure History (I : Instance ι) (R : Rule ι) (s : State ι) (y : ι → ℝ → ℝ) : Prop where
  reached : Reach I R s
  frozen : ∀ i t, s.t ≤ t → y i t = s.x i
  start : ∀ i t, t ≤ I.r i → y i t = 0
  mono : ∀ i, Monotone (y i)
  cap : ∀ t w : ℝ, t ≤ w → ∑ i, (y i w - y i t) ≤ min w s.t - min t s.t
  hits : ∀ i, s.x i = I.p i → ∃ c, ∀ t, y i t = I.p i ↔ c ≤ t
  grid : I.Grid → s.Grid ∧ ∀ i t, NatTime t → NatTime (y i t)
  observation : ∀ t, 0 ≤ t → t ≤ s.t → Reach I R (atTime y t)
  acts : Stable I R → ∀ t, 0 ≤ t → t < s.t → Follows I R y t

theorem history_start (I : Instance ι) (R : Rule ι) :
    History I R (State.initial ι) (fun _ _ => 0) := by
  refine ⟨Reach.init,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => le_rfl,?_,?_,?_,?_,?_⟩
  · intro t w h
    simp only [sub_self,sum_const_zero]
    exact sub_nonneg.mpr (min_le_min h le_rfl)
  · intro i hi;exact False.elim ((I.pp i).ne hi)
  · exact fun _ => ⟨⟨NatTime.zero,fun _ => NatTime.zero⟩,fun _ _ _ => NatTime.zero⟩
  · intro t ht hu
    have he : t = 0 := le_antisymm hu ht
    subst t;exact Reach.init
  · exact fun _ _ ht hu => False.elim (hu.not_ge ht)

namespace State

def extend (s : State ι) (a : Option ι) (u : ℝ) (y : ι → ℝ → ℝ) (i : ι) (t : ℝ) :=
  y i t + inc a (piece s.t (u-s.t) t) i

variable {y : ι → ℝ → ℝ}

omit [Fintype ι] in
theorem past (hu : s.t ≤ u) (a : Option ι) {t : ℝ} (h : t ≤ s.t) (i : ι) :
    s.extend a u y i t = y i t := by
  rw [extend,piece.start (sub_nonneg.mpr hu) h,inc_zero,add_zero]

theorem during (h : History I R s y) (a : Option ι) {t : ℝ} (ht : s.t ≤ t) (he : t ≤ u) (i : ι) :
    s.extend a u y i t = s.x i + inc a (t-s.t) i := by
  rw [extend,h.frozen i t ht,piece,max_eq_left (sub_nonneg.mpr ht),
    min_eq_left (sub_le_sub_right he _)]

theorem finish (h : History I R s y) (a : Option ι) {t : ℝ} (hu : s.t ≤ u) (ht : u ≤ t) (i : ι) :
    s.extend a u y i t = (s.next a u).x i := by
  rw [extend,h.frozen i t (hu.trans ht),piece.done (by linarith)];rfl

theorem at_during (h : History I R s y) (a : Option ι) {t : ℝ} (ht : s.t ≤ t) (he : t ≤ u) :
    atTime (s.extend a u y) t = s.next a t := atTime_eq (during h a ht he) rfl

omit [Fintype ι] in
theorem at_past (hu : s.t ≤ u) (a : Option ι) {t : ℝ} (ht : t ≤ s.t) :
    atTime (s.extend a u y) t = atTime y t := atTime_eq (past hu a ht) rfl

end State
end OFT
