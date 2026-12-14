import ST.Offers
import ST.Lane
/-! Lists of observations for the two heads and four anchored chains.
Short wings literally end; there are no fake witnesses or positive
padding costs. -/
namespace ST
open Deal Local
abbrev Form := ℕ → ℕ → ℚ
structure Obs where
  h : ℕ
  s : ℕ
  price : ℝ

def Obs.Valid (e : Obs) : Prop := 1≤e.h ∧ e.s < slotCount e.h ∧ 0≤e.price

noncomputable section
def value (l : List Obs) (f : Form) : ℝ :=
  (l.map fun e => (f e.h e.s:ℝ)*e.price).sum

abbrev Sane (l : List Obs) := ∀ e ∈ l, e.Valid

def observe (l : List Obs) (ok : Sane l) : Input (Fin l.length) :=
  ⟨Finset.univ,fun i => (l.get i).h,fun i => (l.get i).s,fun i => (l.get i).price,
    fun i _ => (ok _ (l.get_mem i)).1,fun i _ => (ok _ (l.get_mem i)).2.1,
    fun i _ => (ok _ (l.get_mem i)).2.2⟩

theorem value_cons (x : Obs) (l) (f) : value (x::l) f = (f x.h x.s:ℝ)*x.price + value l f := by
  simp [value]
theorem value_append (l t) (f) : value (l++t) f = value l f + value t f := by simp [value]
theorem value_nil (f) : value [] f = 0 := by simp [value]

theorem value_congr (l : List Obs) {f g : Form}
    (h : ∀ e ∈ l, f e.h e.s = g e.h e.s) : value l f = value l g := by
  unfold value
  exact congrArg List.sum (List.map_congr_left fun e he => by rw [h _ he])

theorem value_add (l : List Obs) (f g : Form) :
    value l (fun h s => f h s + g h s) = value l f + value l g := by
  induction l with
  | nil => simp [value]
  | cons e l ih => rw [value_cons,value_cons,value_cons,ih,Rat.cast_add];ring

theorem value_sub (l : List Obs) (f g : Form) :
    value l (fun h s => f h s - g h s) = value l f - value l g := by
  induction l with
  | nil => simp [value]
  | cons e l ih => rw [value_cons,value_cons,value_cons,ih,Rat.cast_sub];ring

theorem observe_eq (l : List Obs) (ok : Sane l) (f : Form) :
    (observe l ok).eval f = value l f := by
  let F := fun e : Obs => (f e.h e.s:ℝ)*e.price
  change (∑ i : Fin l.length, F (l.get i)) = (l.map F).sum
  conv_rhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
  rfl

def report (i u v : ℕ) : Field → Form
  | .p => fun h s => if h=1 ∧ s=side i then 1 else 0
  | .q => fun h s => if h=1 ∧ s≠side i then 1 else 0
  | .l => fun h s => deep (fstArm i) h s (h+1)
  | .l' => fun h s => deep (fstArm i) h s h
  | .r => fun h s => deep (sndArm i) h s h
  | .r' => fun h s => deep (sndArm i) h s (h-1)
  | .z => fun h s => deep (sndArm i) h s (max 3 h)
  | .x => fun h s => deep (other (fstArm i)) h s (h-1)
  | .x' => fun h s => deep (other (fstArm i)) h s (min (u+1) (h-1))
  | .u => fun h s => deep (other (sndArm i)) h s (h-1)
  | .u' => fun h s => deep (other (sndArm i)) h s (min (v+1) (h-1))
  | .tax => fee i (3+u+v)

def quote (l : List Obs) (i u v : ℕ) : Book := fun fld => value l (report i u v fld)
def rebateForm : Form := fun h _ => rebate h

theorem read_eq (l : List Obs) (ok : Sane l) (i u v : ℕ) :
    (observe l ok).read i u v = quote l i u v := by
  funext fld
  rw [quote,←observe_eq l ok]
  cases fld <;> rfl

theorem obs_bound (l : List Obs) (ok : Sane l) {a b : ℝ}
    (one : ∀ i<12, value l (offer 1 i) ≤ a)
    (three : ∀ i<12, value l (offer 3 i) ≤ b)
    (more : ∀ i<8, ∀ u<4, ∀ v<4,
      value l (offer 1 i) + f (3+u+v) (quote l i u v) ≤ a) :
    value l rebateForm ≤ rates.r*a + rates.t*b := by
  rw [←observe_eq l ok]
  apply (observe l ok).bound
  · simpa only [observe_eq] using one
  · simpa only [observe_eq] using three
  simpa only [read_eq,observe_eq] using more

end
end ST
