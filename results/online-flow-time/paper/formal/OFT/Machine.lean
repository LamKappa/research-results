module

public import OFT.Cursor

/-! A job's realized chain is input to the machine, never to its
dispatch rule. The dispatcher sees a board of live jobs with current
cursors. The other entries on the board are constants. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

structure Instance (ι : Type) where
  r : ι → ℝ
  g : ι → Gaps
  rn : ∀ i, 0 ≤ r i
  pos : ∀ i, Positive (g i)
  ne : ∀ i, g i ≠ []

structure State (ι : Type) where
  t : ℝ
  x : ι → ℝ

structure Board (ι : Type) where
  live : Finset ι
  op : ι → Cursor
  x : ι → ℝ
  r : ι → ℝ

abbrev Rule (ι : Type) := Board ι → Option ι

variable {ι : Type}

def State.initial (ι : Type) : State ι := ⟨0, fun _ => 0⟩

def Rule.Sound (R : Rule ι) :=
  ∀ b, (R b = none → b.live = ∅) ∧ ∀ i, R b = some i → i ∈ b.live

def inc (a : Option ι) (d : ℝ) (i : ι) : ℝ := by
  classical exact if a = some i then d else 0

theorem inc_hit {a : Option ι} {i : ι} (h : a = some i) (d : ℝ) :
    inc a d i = d := by rw [inc,ite_eq_left h]

theorem inc_miss {a : Option ι} {i : ι} (h : a ≠ some i) (d : ℝ) :
    inc a d i = 0 := by rw [inc,ite_eq_right h]

@[simp] theorem inc_none (d : ℝ) (i : ι) : inc none d i = 0 := inc_miss (by simp) _
@[simp] theorem inc_same (d : ℝ) (i : ι) : inc (some i) d i = d := inc_hit rfl _
@[simp] theorem inc_zero (a : Option ι) (i : ι) : inc a 0 i = 0 := by simp [inc]
theorem inc_mono (a : Option ι) (i : ι) {d e : ℝ} (h : d ≤ e) : inc a d i ≤ inc a e i := by
  unfold inc;split <;> simp [h]
theorem inc_nn (a : Option ι) (i : ι) {d : ℝ} (h : 0 ≤ d) : 0 ≤ inc a d i :=
  (inc_zero a i).symm.le.trans (inc_mono a i h)

theorem inc_sum [Fintype ι] (i : ι) (d : ℝ) : ∑ j, inc (some i) d j = d := by
  rw [sum_eq_single i,inc_same]
  · intro j _ h;exact inc_miss (by simp [h.symm]) _
  · simp

def State.next (s : State ι) (a : Option ι) (u : ℝ) : State ι :=
  ⟨u,fun i => s.x i + inc a (u-s.t) i⟩

@[simp] theorem State.next_here (s : State ι) (a : Option ι) : s.next a s.t = s := by
  cases s;simp [State.next]

namespace Instance

def p (I : Instance ι) (i : ι) := (I.g i).sum
theorem pp (I : Instance ι) (i : ι) : 0 < I.p i := (I.pos i).sum_pos (I.ne i)
def Grid (I : Instance ι) := ∀ i, NatTime (I.r i) ∧ Integral (I.g i)

structure OK (I : Instance ι) (s : State ι) : Prop where
  tn : 0 ≤ s.t
  nn : ∀ i, 0 ≤ s.x i
  le : ∀ i, s.x i ≤ I.p i
  start : ∀ i, s.t ≤ I.r i → s.x i = 0

variable [Fintype ι]
def live (I : Instance ι) (s : State ι) : Finset ι :=
  univ.filter fun i => I.r i ≤ s.t ∧ s.x i < I.p i

def board (I : Instance ι) (s : State ι) : Board ι := by
  classical
  exact ⟨I.live s,fun i => if i ∈ I.live s then Cursor.current (I.g i) (s.x i) else default,
    fun i => if i ∈ I.live s then s.x i else 0,
    fun i => if i ∈ I.live s then I.r i else 0⟩

variable {I : Instance ι} {s : State ι} {i : ι}

@[simp] theorem mem_live : i ∈ I.live s ↔ I.r i ≤ s.t ∧ s.x i < I.p i := by simp [live]
@[simp] theorem board_live (I : Instance ι) (s : State ι) : (I.board s).live = I.live s := rfl

theorem op_at (hi : i ∈ I.live s) : (I.board s).op i = Cursor.current (I.g i) (s.x i) := by
  simp only [board,ite_eq_left hi]

theorem x_at (hi : i ∈ I.live s) : (I.board s).x i = s.x i := by simp only [board,ite_eq_left hi]
theorem r_at (hi : i ∈ I.live s) : (I.board s).r i = I.r i := by simp only [board,ite_eq_left hi]

theorem OK.fit (h : I.OK s) (hi : i ∈ I.live s) :
    ((I.board s).op i).Fits (I.g i) (s.x i) := by
  rw [op_at hi]
  exact Cursor.current_fits (I.pos i) (h.nn i) (mem_live.mp hi).2

theorem no_service (I : Instance ι) (s : State ι) (hi : i ∉ I.live s) :
    (I.board s).op i = default ∧ (I.board s).x i = 0 ∧ (I.board s).r i = 0 := by
  simp only [board,ite_eq_right hi,and_self]

omit [Fintype ι] in
theorem start_ok (I : Instance ι) : I.OK (State.initial ι) :=
  ⟨le_rfl,fun _ => le_rfl,fun i => (I.pp i).le,fun _ _ => rfl⟩

def Done (I : Instance ι) (s : State ι) := ∀ i, s.x i = I.p i

/-- A positive interval with no interior release or operation end.
Partial intervals are allowed, so the observation time is arbitrary. -/
structure Step (I : Instance ι) (s : State ι) (a : Option ι) (u : ℝ) : Prop where
  ok : I.OK s
  lt : s.t < u
  releases : ∀ i, s.t < I.r i → u ≤ I.r i
  idle : a = none → I.live s = ∅
  busy : ∀ i, a = some i → i ∈ I.live s ∧ s.x i + (u-s.t) ≤ ((I.board s).op i).stop

namespace Step
variable {a : Option ι} {u v : ℝ} (h : I.Step s a u)
include h

theorem active (he : a = some i) : i ∈ I.live s := (h.busy i he).1

theorem remains (he : a = some i) :
    (s.next a u).x i ≤ ((I.board s).op i).stop := by
  simp only [State.next,inc_hit he]
  exact (h.busy _ he).2

theorem next_ok : I.OK (s.next a u) := by
  refine ⟨h.ok.tn.trans h.lt.le,fun i => add_nonneg (h.ok.nn i)
    (inc_nn _ _ (sub_nonneg.mpr h.lt.le)),?_,?_⟩
  · intro i
    by_cases he : a = some i
    · exact (h.remains he).trans ((h.ok.fit (h.active he)).finish (I.pos i))
    · simpa only [State.next,inc_miss he,add_zero] using h.ok.le i
  · intro i hi
    have hi' : s.t < I.r i := h.lt.trans_le hi
    have he : a ≠ some i := fun e => hi'.not_ge (mem_live.mp (h.active e)).1
    simp only [State.next,inc_miss he,h.ok.start i hi'.le,add_zero]

theorem shorten (hv : s.t < v) (hu : v ≤ u) : I.Step s a v := by
  refine ⟨h.ok,hv,fun i e => hu.trans (h.releases i e),h.idle,?_⟩
  intro i e
  exact ⟨h.active e,(add_le_add le_rfl (sub_le_sub_right hu _)).trans (h.busy i e).2⟩

theorem newly_live (hi : i ∈ I.live (s.next a u)) (hn : i ∉ I.live s) :
    u = I.r i ∧ (s.next a u).x i = 0 := by
  have he : a ≠ some i := fun e => hn (h.active e)
  have hx : (s.next a u).x i = s.x i := by simp [State.next,inc_miss he]
  have hr : s.t < I.r i := lt_of_not_ge fun h' =>
    hn (mem_live.mpr ⟨h',by rw [←hx]; exact (mem_live.mp hi).2⟩)
  have e := (h.releases i hr).antisymm (mem_live.mp hi).1
  exact ⟨e,h.next_ok.start i e.le⟩

theorem persists (hi : i ∈ I.live s) (he : a ≠ some i) :
    i ∈ I.live (s.next a u) ∧ (I.board (s.next a u)).op i = (I.board s).op i ∧
      (s.next a u).x i = s.x i := by
  have hx : (s.next a u).x i = s.x i := by simp [State.next,inc_miss he]
  have hm := mem_live.mp hi
  have hi' : i ∈ I.live (s.next a u) :=
    mem_live.mpr ⟨hm.1.trans h.lt.le,by rw [hx];exact hm.2⟩
  exact ⟨hi',by rw [op_at hi',op_at hi,hx],hx⟩

end Step
end Instance
end OFT
