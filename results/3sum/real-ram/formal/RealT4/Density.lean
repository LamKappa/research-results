import RealT4.Endpoints

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Probability

abbrev Window := Bounds Mark
def lower (g : Grid) (r : Window) := coordinate g r.1 r.2.1
def upper (g : Grid) (r : Window) := coordinate g r.1 r.2.2
def width (g : Grid) (r : Window) := upper g r - lower g r
def val (g : Grid) (r : Window) (p : Pt) := value g r.1 p
def inside (g : Grid) (r : Window) (p : Pt) :=
  decide (lower g r < val g r p ∧ val g r p < upper g r)
def members (g : Grid) (r : Window) := (square (side g)).filter (inside g r)
def count (g : Grid) (r : Window) := (members g r).length
def prefixSize (g : Grid) (r : Window) (j : ℕ) := upto (side g) (members g r) j

def degree (g : Grid) (a : Axis) (r : Window) (t : ℝ) (x : Pt) :=
  (members g r).countP (fun y => decide (dist g a r.1 x y ≤ t))
def closePairs (g : Grid) (a : Axis) (r : Window) (t : ℝ) :=
  total (members g r) (degree g a r t)
def strictPairs (g : Grid) (a : Axis) (r : Window) (t : ℝ) :=
  total (members g r) (fun x =>
    (members g r).countP (fun y => decide (dist g a r.1 x y < t)))
def density (g : Grid) (a : Axis) (r : Window) (t : ℝ) (j : ℕ) :=
  total (members g r) (fun x =>
    if ordinal (side g) x < j then degree g a r t x else 0)

structure OK (g : Grid) (a : Axis) (r : Window) : Prop where
  geom : Valid g a r.1
  left : Certified g a r.1 r.2.1
  right : Certified g a r.1 r.2.2

variable {g : Grid} {a : Axis} {r : Window} {p q : Pt} {t : ℝ}

@[simp] theorem member : p ∈ members g r ↔
    fine (side g) p ∧ lower g r < val g r p ∧ val g r p < upper g r := by
  simp [members,inside]

theorem members_nd (g : Grid) (r : Window) : (members g r).Nodup := (square_nd _).filter _
theorem count_le (g : Grid) (r : Window) : count g r ≤ area g :=
  (List.length_filter_le _ _).trans_eq (square_len _)
theorem within (h : p ∈ members g r) : fine (side g) p := (member.mp h).1

theorem nonempty (hc : 0 < count g r) : 0 < width g r := by
  obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp hc
  obtain ⟨_,hl,hu⟩ := member.mp hp
  exact sub_pos.mpr (hl.trans hu)

theorem prefix_full (g : Grid) (r : Window) :
    prefixSize g r (area g) = count g r :=
  List.countP_eq_length.mpr (fun _ h => decide_eq_true (toOrdinal (within h)))

theorem density_full (g : Grid) (a : Axis) (r : Window) (t : ℝ) :
    density g a r t (area g) = closePairs g a r t :=
  total_congr _ (fun _ h => ite_eq_left (toOrdinal (within h)))

@[simp] theorem density_zero (g : Grid) (a : Axis) (r : Window) (t : ℝ) :
    density g a r t 0=0 := total_zero (by simp)

theorem total_sublist {A : Type} {xs ys : List A} (h : xs.Sublist ys) (f : A → ℕ) :
    total xs f ≤ total ys f := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [total_cons];exact ih.trans (Nat.le_add_left _ _)
  | cons_cons _ _ ih => rw [total_cons,total_cons]; exact Nat.add_le_add_left ih _

theorem count_mono {A : Type} (l : List A) (f k : A → Bool)
    (h : ∀ x ∈ l, f x=true → k x=true) : l.countP f ≤ l.countP k := by
  rw [count_eq,count_eq]
  apply total_le
  intro x hx
  cases he : f x
  · exact Nat.zero_le _
  · rw [h x hx he]

theorem count_sub {A : Type} {xs ys : List A} (e : xs.Sublist ys) (b : A → Bool) :
    xs.countP b ≤ ys.countP b := by
  rw [count_eq,count_eq];exact total_sublist e _

theorem degree_bounded (g : Grid) (a : Axis) (r : Window) (t : ℝ) (x : Pt) :
    degree g a r t x ≤ count g r := List.countP_le_length

theorem dense_subset {l : List Pt} (hl : l.Sublist (members g r))
    (all : ∀ x ∈ l, ∀ y ∈ l, dist g a r.1 x y < t) :
    l.length*l.length ≤ strictPairs g a r t := by
  let f := fun x => (members g r).countP (fun y => decide (dist g a r.1 x y < t))
  change _ ≤ total (members g r) f
  apply le_trans _ (total_sublist hl f)
  rw [← total_const]
  apply total_le
  intro x hx
  have hfull := (List.countP_eq_length (l:=l) (p:=fun y => decide (dist g a r.1 x y<t))).mpr
      (fun y hy => decide_eq_true (all x hx y hy))
  exact hfull.symm.le.trans (count_sub hl _)

theorem dense_all (h : ∀ x ∈ members g r, ∀ y ∈ members g r, dist g a r.1 x y ≤ t) :
    closePairs g a r t=count g r*count g r := by
  apply Eq.trans _ (total_const (members g r) (count g r))
  exact total_congr _ (fun x hx => List.countP_eq_length.mpr
    (fun y hy => decide_eq_true (h x hx y hy)))

theorem strict_below {b : ℝ} (h : ∀ x ∈ members g r, ∀ y ∈ members g r,
    dist g a r.1 x y < t → dist g a r.1 x y ≤ b) :
    strictPairs g a r t ≤ closePairs g a r b :=
  total_le (fun x hx => count_mono _ _ _ (fun y hy he =>
    decide_eq_true (h x hx y hy (of_decide_eq_true he))))

end RealT4.Det
