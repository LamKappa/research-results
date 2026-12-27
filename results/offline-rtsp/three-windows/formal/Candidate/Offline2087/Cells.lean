import Candidate.Offline2087.Mix

/-! Actual rotation candidates. The proof uses a subdivision with at
most one cell between consecutive breakpoints. The program may directly
enumerate all interior midpoints of pairs, so it does not rely on
access to a comparison-dependent order of the breaks. -/
namespace Offline2087.Circle
open OnlineRTSP OnlineRTSP.Network
abbrev Cell := Rat × Rat
def mid (p : Cell) := (p.1+p.2)/2
def len (p : Cell) := p.2-p.1
def cells (a b : Rat) : List Rat → List Cell
  | [] => [(a,b)]
  | x::l => if a<x ∧ x<b then cells a x l ++ cells x b l else cells a b l

def endpoints (H : Rat) (l : List Rat) := 0::H::l
def pairs (H : Rat) (l : List Rat) :=
  (endpoints H l).flatMap fun u => (endpoints H l).map (Prod.mk u)
def phases (H : Rat) (l : List Rat) :=
  ((pairs H l).filter fun p => decide (0 ≤ p.1 ∧ p.1<p.2 ∧ p.2≤H)).map mid

theorem range {a b : Rat} {l : List Rat} {u : Cell} (h : a<b) (m : u ∈ cells a b l) :
    a ≤ u.1 ∧ u.1<u.2 ∧ u.2 ≤ b ∧ (u.1=a ∨ u.1 ∈ l) ∧ (u.2=b ∨ u.2 ∈ l) := by
  induction l generalizing a b with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨Rat.le_refl,h,Rat.le_refl,.inl rfl,.inl rfl⟩
  | cons x xs ih =>
    rw [cells] at m
    split at m
    · next t =>
      rcases List.mem_append.mp m with v|v
      · have := ih t.1 v;grind
      · have := ih t.2 v;grind
    · have := ih h m;grind

theorem mid_range {a b : Rat} {l : List Rat} {u : Cell} (h : a<b) (m : u ∈ cells a b l) :
    a < mid u ∧ mid u < b := by have := range h m;unfold mid;grind

theorem real_candidates {H : Rat} {l : List Rat} {u : Cell} (h : 0<H)
    (m : u ∈ cells 0 H l) : mid u ∈ phases H l := by
  obtain ⟨a,b,c,d,e⟩ := range h m
  have t : u ∈ pairs H l := by
    apply List.mem_flatMap.mpr
    refine ⟨u.1,?_,List.mem_map.mpr ⟨u.2,?_,rfl⟩⟩ <;> simp only [endpoints,List.mem_cons] <;> grind
  exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨t,decide_eq_true ⟨a,b,c⟩⟩,rfl⟩

theorem phases_valid {H : Rat} {l : List Rat} {s : Rat}
    (h : s ∈ phases H l) : 0<s ∧ s<H := by
  obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
  have k := of_decide_eq_true (List.mem_filter.mp m).2
  unfold mid;grind

theorem total (a b : Rat) (l : List Rat) : sumOn (cells a b l) len=b-a := by
  induction l generalizing a b with
  | nil => change b-a+0=_;rw [Rat.add_zero]
  | cons x l ih =>
    rw [cells];split
    · rw [sum_append,ih,ih];grind
    · exact ih a b

def before (x : Rat) (t : Cell) := if mid t < x then len t else 0
theorem before_eq {a b x : Rat} (h : a<b) (l : List Rat)
    (m : x∈l ∨ x≤a ∨ b≤x) :
    sumOn (cells a b l) (before x) = max a (min b x) - a := by
  induction l generalizing a b with
  | nil =>
    change (if (a+b)/2 < x then b-a else 0)+0 = _
    grind
  | cons y l ih =>
    rw [cells];split
    · next q =>
      rw [sum_append,ih q.1 (by grind),ih q.2 (by grind)];grind
    · exact ih h (by grind)

def random (H : Rat) (h : 0<H) (l : List Rat) : Mix Cell where
  rows := cells 0 H l
  weight t := len t*(1/H)
  nn t m := by
    have left := (range h m).2.1
    have n : 0≤1/H := by
      apply Rat.le_of_mul_le_mul_right _ h
      rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt h)];decide
    exact Rat.mul_nonneg (by unfold len;grind) n
  total := by
    rw [sum_scale,total]
    have e := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt h)
    grind

def test (x t : Rat) : Rat := if t<x then 1 else 0
def clipped (H x : Rat) := max 0 (min H x)

theorem cdf {H : Rat} (h : 0<H) {l : List Rat} {x : Rat}
    (m : x∈l ∨ x≤0 ∨ H≤x) :
    (random H h l).avg (fun u => test x (mid u)) = clipped H x/H := by
  have f (u : Cell) : (random H h l).weight u * test x (mid u)=before x u * (1/H) := by
    change len u*(1/H)*test x (mid u)=_
    unfold test before;split <;> grind
  rw [Mix.avg,sumOn_congr _ (fun u _ => f u),sum_scale]
  change sumOn (cells 0 H l) _ * _ = _
  rw [before_eq h l m,clipped];grind

end Offline2087.Circle
