import Candidate.Optimum

namespace OnlineRTSP
variable {n : Nat}

theorem half_nonneg (d : Data n) (x : Site n) : 0 ≤ half d x := by
  cases x with
  | none => rw [half];grind
  | some i => have := d.work_nonneg i;rw [half];grind

theorem half_twice (d : Data n) (i : Fin n) :
    half d (some i) + half d (some i) = d.work i := by
  rw [half]
  grind

def edge (d : Data n) (x y : Site n) : Rat :=
  if x = y then 0 else half d x + d.dist x y + half d y

def shadow (d : Data n) : Data n where
  dist := edge d
  work := fun _ => 0
  diag := by intro x;simp [edge]
  symm := by
    intro x y
    have h := d.symm x y
    unfold edge
    grind
  nonneg := by
    intro x y
    have h := d.nonneg x y
    have a := half_nonneg d x
    have b := half_nonneg d y
    unfold edge
    grind
  tri := by
    intro x y z
    have h := d.tri x y z
    have h₁ := half_nonneg d x
    have h₂ := half_nonneg d y
    have h₃ := half_nonneg d z
    have h₄ := d.nonneg x y
    have h₅ := d.nonneg y z
    unfold edge
    grind
  work_nonneg := by intro;grind

@[simp] theorem shadow_work (d : Data n) (i : Fin n) : (shadow d).work i = 0 := rfl
theorem shadow_step (d : Data n) {x y : Site n} (h : x ≠ y) :
    (shadow d).dist x y = half d x + d.dist x y + half d y := by simp [shadow,edge,h]

theorem shadow_depot (d : Data n) (x : Site n) :
    (shadow d).dist x none = half d x + d.dist x none := by
  cases x with
  | none => rw [(shadow d).diag,d.diag,half];grind
  | some i => rw [shadow_step d (by simp)]
              change _ + half d none = _
              rw [show half d none = 0 from rfl,Rat.add_zero]

theorem shifted_nonneg (d : Data n) {r : Calendar n} (h : ∀ i, 0 ≤ r i) (i : Fin n) :
    0 ≤ shifted d r i := by
  have a := half_nonneg d (some i)
  have b := h i
  unfold shifted
  grind

/-- A notification scheduled from a known release may fire at the very same time. -/
def notifyLeaf (d : Data n) (t : Rat) (i : Fin n) (msg : Option Rat) : Option Rat :=
  msg.bind fun v =>
    let w := v + half d (some i)
    if w ≤ t then some w else none

theorem notifyLeaf_eq (d : Data n) (r : Calendar n) (t : Rat) (i : Fin n) :
    notifyLeaf d t i (Released r t i) = Released (shifted d r) t i := by
  have h := half_nonneg d (some i)
  by_cases v : r i ≤ t
  · simp only [notifyLeaf,Released,v,ite_true,Option.bind_some,shifted]
    rfl
  · have u : ¬r i + half d (some i) ≤ t := by grind
    simp [notifyLeaf,Released,v,u,shifted]

theorem finish_shadow (d : Data n) (r : Calendar n) (xs : List (Fin n)) (x : Site n)
    (s : Rat) (h : xs.Nodup) (fresh : ∀ i ∈ xs, x ≠ some i) :
    finish (shadow d) (shifted d r) x s xs = leafFinish d r x s xs := by
  induction xs generalizing x s with
  | nil => rw [finish,leafFinish,shadow_depot];grind
  | cons i is ih =>
    have h₀ := fresh i (List.mem_cons_self ..)
    have h₁ := List.nodup_cons.mp h
    rw [finish,leafFinish,shadow_work,Rat.add_zero,shadow_step d h₀]
    rw [ih _ _ h₁.2 (by intro j hj;grind)]
    congr 1
    grind

theorem full_shadow_cost (d : Data n) (r : Calendar n) {xs : List (Fin n)}
    (h : Full xs) : finish (shadow d) (shifted d r) none 0 xs = finish d r none 0 xs := by
  rw [finish_shadow d r _ _ _ h.once (by simp),same_closed_cost]

theorem OPT_shadow (d : Data n) (r : Calendar n) :
    OPT (shadow d) (shifted d r) = OPT d r := by
  have l := OPT_le_order (shadow d) (shifted d r) (optimum_full d r)
  rw [full_shadow_cost d r (optimum_full d r)] at l
  have u := OPT_le_order d r (optimum_full (shadow d) (shifted d r))
  rw [← full_shadow_cost d r (optimum_full (shadow d) (shifted d r))] at u
  unfold OPT at *
  grind

end OnlineRTSP
