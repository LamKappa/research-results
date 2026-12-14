import RealT4.HeavyPoint

/-! Symmetric balance argument. tail true counts strictly larger values,
tail false counts strictly smaller values. Both exclude the entire tie class. -/
noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Probability

def factor : ℕ := 262144
def tail (g : Grid) (r : Window) (f : Bool) (z : ℝ) :=
  (members g r).countP (fun y => decide (sign f z < sign f (val g r y)))
def long (p k : ℕ) := factor*(p-k) < p
instance (p k : ℕ) : Decidable (long p k) :=
  inferInstanceAs (Decidable (factor*(p-k)<p))
def balanced (g : Grid) (r : Window) (z : ℝ) :=
  ∀ f, ¬long (count g r) (tail g r f z)

theorem count_bound {A : Type} (l : List A) (f k : A → Bool)
    (he : ∀ x ∈ l, f x=true → k x=true → False) :
    l.countP f+l.countP k ≤ l.length := by
  rw [count_eq,count_eq,←total_sum]
  apply le_trans _ ((total_const l 1).le.trans (by simp))
  apply total_le
  intro x hx
  have h := he x hx
  cases hf : f x <;> cases hk : k x <;> simp [unit]
  exact h hf hk

variable {g : Grid} {a : Axis} {r : Window} {t z : ℝ} {x : Pt} {f : Bool}

theorem tail_total (g : Grid) (r : Window) (f : Bool) (z : ℝ) :
    tail g r f z ≤ count g r := List.countP_le_length

theorem balanced_inside (hc : 0<count g r) (h : balanced g r z) :
    lower g r < z ∧ z < upper g r := by
  have impossible : ∀ f, tail g r f z ≠ count g r := by
    intro f he
    have hbad := h f
    rw [he,long,Nat.sub_self,Nat.mul_zero] at hbad
    exact hbad hc
  constructor
  · by_contra he
    apply impossible true
    apply List.countP_eq_length.mpr
    exact fun y hy => decide_eq_true ((le_of_not_gt he).trans_lt (member.mp hy).2.1)
  · by_contra he
    apply impossible false
    apply List.countP_eq_length.mpr
    exact fun y hy => decide_eq_true (neg_lt_neg ((member.mp hy).2.2.trans_le (le_of_not_gt he)))

theorem tail_excludes (v : OK g a r) (hx : x ∈ members g r)
    (hz : sign f (val g r x)+2*t ≤ sign f z) :
    tail g r f z + degree g a r t x ≤ count g r := by
  apply count_bound
  intro y hy hp hq
  have hl : sign f z < sign f (val g r y) := of_decide_eq_true hp
  have ht : dist g a r.1 x y ≤ t := of_decide_eq_true hq
  have he := v.geom.dist_le (within hx) (within hy) ht
  cases f <;> simp [sign,val] at hl hz <;> linarith

theorem first_tail (v : OK g a r) (hx : x ∈ members g r)
    (h : count g r ≤ 65536*degree g a r t x)
    (hz : sign f (val g r x)+2*t ≤ sign f z) :
    ¬long (count g r) (tail g r f z) := by
  have := tail_excludes v hx hz
  unfold long factor;omega

theorem mass_at_zero (v : OK g a r) (hx : x ∈ members g r)
    (h : count g r ≤ 65536*degree g a r 0 x) : balanced g r (val g r x) := by
  intro f
  exact first_tail v hx h (by simp)

def lower16 (f : Bool) (x t : ℝ) := if f then x else x-16*t
def upper16 (f : Bool) (x t : ℝ) := if f then x+16*t else x

theorem near_old (g : Grid) (r : Window) (f : Bool) (x : Pt)
    {z t : ℝ} (hz : sign f z ≤ sign f (val g r x)+16*t) :
    tail g r (!f) z + tail g r f (val g r x) ≤
      count g r + cluster g r (lower16 f (val g r x) t) (upper16 f (val g r x) t) := by
  unfold tail cluster count
  have hc := total_const (members g r) 1
  rw [Nat.mul_one] at hc
  rw [count_eq,count_eq,count_eq,←hc,←total_sum,←total_sum]
  apply total_le
  intro y _
  cases f <;> simp only [sign,lower16,upper16,Bool.not_false,Bool.not_true,
    ite_true,ite_false,Bool.false_eq_true,unit,decide_eq_true_eq] at hz ⊢ <;>
    split_ifs <;> first | omega | grind

theorem second_tail (v : OK g a r) (s : Selected g a r t) (ht : 0<t)
    (far : long (count g r) (tail g r f (val g r x)))
    (hz : sign f z ≤ sign f (val g r x)+16*t) :
    ¬long (count g r) (tail g r (!f) z) := by
  have he : upper16 f (val g r x) t - lower16 f (val g r x) t ≤ 16*t := by
    cases f <;> simp [upper16,lower16]
  have h₁ := s.sparse.sixteen v ht he
  have h₂ := near_old g r f x hz
  unfold long factor at *
  omega

theorem alternative (v : OK g a r) (s : Selected g a r t) (hx : x ∈ members g r)
    (hd : count g r ≤ 65536*degree g a r t x)
    (far : long (count g r) (tail g r f (val g r x)))
    (hl : sign f (val g r x)+2*t ≤ sign f z)
    (hu : sign f z ≤ sign f (val g r x)+16*t) :
    balanced g r z := by
  have ht : 0<t := lt_of_le_of_ne s.scale_nonneg (by
    intro he;rw [←he] at hd;exact mass_at_zero v hx hd f far)
  have h₁ := first_tail v hx hd hl
  have h₂ := second_tail v s ht far hu
  intro b
  cases f <;> cases b <;> assumption

end RealT4.Det
