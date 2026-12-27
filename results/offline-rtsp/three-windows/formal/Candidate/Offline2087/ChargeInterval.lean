import Candidate.Offline2087.Rent
namespace Offline2087.Rent
open OnlineRTSP OnlineRTSP.Network Quota

theorem empty_interval {t u x : Rat} {l : List Rat} {c : Circle.Cell} (h : t<u)
    (k : c ∈ Circle.cells t u l) (b : x ∈ l) : x≤c.1 ∨ c.2≤x := by
  induction l generalizing t u with
  | nil => contradiction
  | cons a l ih =>
    rw [Circle.cells] at k
    have y := List.mem_cons.mp b
    split at k
    · next v =>
      rcases List.mem_append.mp k with d|d
      · rcases y with rfl|m
        · exact .inr (Circle.range v.1 d).2.2.1
        · exact ih v.1 d m
      · rcases y with rfl|m
        · exact .inl (Circle.range v.2 d).1
        · exact ih v.2 d m
    · rcases y with rfl|m
      · have r := Circle.range h k;grind
      · exact ih h k m

theorem telescope (f : Rat → Rat) (t u : Rat) (l : List Rat) :
    sumOn (Circle.cells t u l) (fun b => f b.1-f b.2)=f t-f u := by
  induction l generalizing t u with
  | nil => exact Rat.add_zero _
  | cons a l ih =>
    rw [Circle.cells];split
    · rw [sum_append,ih,ih];grind
    · exact ih _ _

namespace Ground
variable {V : Type} [DecidableEq V] {a : Ground V} {p : Marking V} {t u : Rat}
    {k x y : V} {e : Edge V} {s : Payment V} {l : List (Payment V)} {c : Circle.Cell}

structure Interval (a : Ground V) (p : Marking V) (c : Circle.Cell) : Prop where
  rise : c.1<c.2
  positive : 0≤c.1
  gap : ∀ v ∈ a.xs, a.height v≤c.1 ∨ c.2≤a.height v
  sep : a.separated p c.2

omit [DecidableEq V] in
theorem tick (h : 0≤t) (d : t<u) (k : c ∈ a.cutTimes t u) (v : a.separated p u) :
    a.Interval p c :=
  ⟨(Circle.range d k).2.1,Rat.le_trans h (Circle.range d k).1,
    fun _ q => empty_interval d k (List.mem_map.mpr ⟨_,q,rfl⟩),
    fun e m r => Rat.le_trans (Circle.range d k).2.2.1 (v e m r)⟩

theorem Interval.merged (b : a.Interval p c) (h : a.Sound)
    (bound : a.cap e < c.2) (inside : Within a.xs e) :
    a.sector p k c.1 e.1=a.sector p k c.1 e.2 := by
  have left := b.gap _ inside.1;have right := b.gap _ inside.2
  have t := h.ends e
  have same : p.label (a.near e.1)=p.label (a.near e.2) := by
    by_cases m : p.label (a.near e.1)=p.label (a.near e.2)
    · exact m
    have z : c.2≤a.d.d (a.near e.1) (a.near e.2) :=
      b.sep (a.near e.1,a.near e.2) ⟨h.nearest _,h.nearest _⟩ m
    have := a.separation e;grind
  simp only [sector,same,inside.1,inside.2]
  grind

omit [DecidableEq V] in
theorem leg_mono (a : Ground V) (x : V) (u : Rat) {c : Circle.Cell} (t : c.1<c.2) :
    0≤a.leg x u c.2-a.leg x u c.1 := by unfold leg;grind

theorem marker (a : Ground V) (p : Marking V) (c : Circle.Cell) (x : V)
    (k : c.1<c.2) (nd : p.free.Nodup) (u : Rat) (limit : c.2≤u) :
    sumOn p.free (fun w => if a.sector p w c.1 x then c.2-c.1 else 0) ≤
      a.leg x u c.2-a.leg x u c.1 := by
  by_cases on : x∈a.xs ∧ a.height x ≤ c.1
  · have q := indicator_le_one nd (p.label (a.near x)) (u:=c.2-c.1) (by grind)
    simp only [sector,decide_eq_true_eq,on.1,on.2,true_and]
    unfold leg
    have u₀ : max 0 (min c.1 u - a.height x) = c.1-a.height x := by grind
    have u₁ : max 0 (min c.2 u - a.height x) = c.2-a.height x := by grind
    rw [u₀,u₁];grind
  · have empty (w : V) : a.sector p w c.1 x=false := by
      unfold sector;grind
    simp only [empty,Bool.false_eq_true,ite_false,all_zero]
    exact leg_mono a _ _ k

theorem Interval.payment (b : a.Interval p c) (h : a.Sound)
    (nd : p.free.Nodup) (inside : Within a.xs e) :
    2*load (a.round p c) e ≤ a.room e c.1-a.room e c.2 := by
  rw [load,round,sum_map,←sum_left]
  have k := b.rise
  by_cases l : c.2≤a.cap e
  · have m := marker a p c e.1 k nd _ l
    have n := marker a p c e.2 k nd _ l
    have eq : a.room e c.1 - a.room e c.2 =
        (a.leg e.1 (a.cap e) c.2 - a.leg e.1 (a.cap e) c.1)+
        (a.leg e.2 (a.cap e) c.2 - a.leg e.2 (a.cap e) c.1) := by
      unfold room consumed;grind
    rw [eq]
    apply Rat.le_trans _ (Rat.le_trans (Rat.add_le_add_right.mpr m) (Rat.add_le_add_left.mpr n))
    rw [←sumOn_add];apply sumOn_mono
    intro w _
    simp only [event,crosses]
    by_cases h₁ : a.sector p w c.1 e.1=true <;> by_cases h₂ : a.sector p w c.1 e.2=true <;> grind
  · have f (w : V) : crosses (a.event p c w).side e=false := by
      simp only [event,crosses,b.merged (k:=w) h (by grind) inside];simp
    simp only [f,Bool.false_eq_true,ite_false,Rat.mul_zero,all_zero]
    have m := leg_mono a e.1 (a.cap e) k
    have n := leg_mono a e.2 (a.cap e) k
    unfold room consumed;grind
end Ground
end Offline2087.Rent
