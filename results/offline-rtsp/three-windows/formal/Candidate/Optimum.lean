import Candidate.Phys

/-! The offline benchmark is defined without passing an optimal witness to a policy. -/
namespace OnlineRTSP
variable {n : Nat}

def words (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k+1 => (List.finRange n).flatMap fun i => (words n k).map (i :: ·)

theorem mem_words {xs : List (Fin n)} {k : Nat} : xs ∈ words n k ↔ xs.length = k := by
  induction k generalizing xs with
  | zero => simp [words]
  | succ k ih =>
    cases xs with
    | nil => simp [words,List.mem_flatMap]
    | cons i is => simp [words,List.mem_flatMap,List.mem_finRange,ih]

def orders (n : Nat) : List (List (Fin n)) :=
  (words n n).filter fun xs => decide (xs.Perm (List.finRange n))

@[simp] theorem mem_orders {xs : List (Fin n)} : xs ∈ orders n ↔ Full xs := by
  simp only [orders,List.mem_filter,mem_words,decide_eq_true_eq,Full]
  exact ⟨And.right, fun h => ⟨h.length_eq.trans List.length_finRange,h⟩⟩

def cheapest {α : Type} (cost : α → Rat) (x : α) : List α → α
  | [] => x
  | y :: ys => cheapest cost (if cost x ≤ cost y then x else y) ys

theorem cheapest_mem {α : Type} (cost : α → Rat) (x : α) (xs : List α) :
    cheapest cost x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [cheapest]
  | cons y ys ih =>
    rw [cheapest]
    split <;> simp only [List.mem_cons] at * <;> grind

theorem cheapest_le {α : Type} (cost : α → Rat) (x : α) (xs : List α) {z : α}
    (h : z ∈ x :: xs) : cost (cheapest cost x xs) ≤ cost z := by
  induction xs generalizing x z with
  | nil => simp only [List.mem_singleton] at h;rw [h,cheapest];grind
  | cons y ys ih =>
    rw [cheapest]
    have all : ∀ v, cost (cheapest cost v ys) ≤ cost v :=
      fun v => ih v (List.mem_cons_self ..)
    split <;> simp only [List.mem_cons] at * <;> grind

def optimumOrder (d : Data n) (r : Calendar n) : List (Fin n) :=
  cheapest (finish d r none 0) (List.finRange n) (orders n)
def OPT (d : Data n) (r : Calendar n) : Rat := finish d r none 0 (optimumOrder d r)

theorem optimum_full (d : Data n) (r : Calendar n) : Full (optimumOrder d r) := by
  have h := cheapest_mem (finish d r none 0) (List.finRange n) (orders n)
  rcases List.mem_cons.mp h with eq|h
  · change Full (cheapest _ _ _)
    rw [eq]
    exact List.Perm.refl _
  · exact mem_orders.mp h

theorem OPT_le_order (d : Data n) (r : Calendar n) {xs : List (Fin n)} (h : Full xs) :
    OPT d r ≤ finish d r none 0 xs :=
  cheapest_le (finish d r none 0) _ _ (List.mem_cons.mpr (.inr (mem_orders.mpr h)))

theorem OPT_le {d : Data n} {r : Calendar n} {xs : Path n}
    (h : Feasible d r xs) : OPT d r ≤ elapsed d xs :=
  Rat.le_trans (OPT_le_order d r h.2.2) (direct_le h)

theorem OPT_attained (d : Data n) (r : Calendar n) :
    ∃ xs, Feasible d r xs ∧ elapsed d xs = OPT d r :=
  ⟨_,direct_feasible d r (optimum_full d r)⟩

theorem true_optimum (d : Data n) (r : Calendar n) (c : Rat) :
    c = OPT d r ↔ (∃ xs, Feasible d r xs ∧ elapsed d xs = c) ∧
      ∀ ys, Feasible d r ys → c ≤ elapsed d ys := by
  constructor
  · rintro rfl
    exact ⟨OPT_attained d r,fun _ h => OPT_le h⟩
  · rintro ⟨⟨xs,hx,rfl⟩,best⟩
    obtain ⟨ys,hy,e⟩ := OPT_attained d r
    have h := best ys hy
    have l := OPT_le hx
    grind

theorem finish_future (d : Data n) (r : Calendar n)
    (x : Site n) (t : Rat) (xs : List (Fin n)) :
    t + d.dist x none ≤ finish d r x t xs := by
  have h := direct_spec d r x t xs
  have l := ran_lower h.1
  rw [h.2.2] at l
  exact l

theorem job_return_lb (d : Data n) (r : Calendar n) (x : Site n) (t : Rat)
    (xs : List (Fin n)) (i : Fin n) (h : i ∈ xs) :
    r i + d.work i + d.dist (some i) none ≤ finish d r x t xs := by
  induction xs generalizing x t with
  | nil => contradiction
  | cons j js ih =>
    rw [finish]
    rcases List.mem_cons.mp h with e|h
    · subst j
      have a := finish_future d r (some i) (max (t+d.dist x (some i)) (r i)+d.work i) js
      grind
    · exact ih _ _ h

theorem OPT_after (d : Data n) (r : Calendar n) (i : Fin n) :
    r i + d.work i + d.dist (some i) none ≤ OPT d r :=
  job_return_lb d r none 0 (optimumOrder d r) i ((optimum_full d r).cover i)

theorem OPT_nonnegative (d : Data n) (r : Calendar n) : 0 ≤ OPT d r := by
  have h := finish_future d r none 0 (optimumOrder d r)
  rw [d.diag] at h
  unfold OPT
  grind

theorem finish_monotone {d : Data n} {r r' : Calendar n} (h : ∀ i, r i ≤ r' i)
    (x : Site n) {t t' : Rat} (ht : t ≤ t') (xs : List (Fin n)) :
    finish d r x t xs ≤ finish d r' x t' xs := by
  induction xs generalizing x t t' with
  | nil => rw [finish,finish];grind
  | cons i is ih =>
    rw [finish,finish]
    exact ih _ (by have a := h i;grind)

theorem OPT_mono (d : Data n) {r r' : Calendar n} (h : ∀ i, r i ≤ r' i) :
    OPT d r ≤ OPT d r' :=
  Rat.le_trans (OPT_le_order d r (optimum_full d r')) (finish_monotone h none (by grind) _)

theorem empty_completion (d : Data 0) (r : Calendar 0) : OPT d r = 0 := by
  have eq : optimumOrder d r = [] := by
    apply List.eq_nil_of_length_eq_zero
    exact (optimum_full d r).length_eq.trans List.length_finRange
  simp [OPT,eq,finish,d.diag,Rat.add_zero]

end OnlineRTSP
