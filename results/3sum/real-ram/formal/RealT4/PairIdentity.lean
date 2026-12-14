import RealT4.Prefix

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Probability

def belowBoth (g : Grid) (r : Window) (p q : Pt) :=
  indicator (val g r p < upper g r) * indicator (val g r q < upper g r)
def belowEither (g : Grid) (r : Window) (p q : Pt) :=
  1 - (1-indicator (val g r p ≤ lower g r)) * (1-indicator (val g r q ≤ lower g r))
def pairWeight (g : Grid) (a : Axis) (r : Window) (t : ℝ) (j : ℕ) (p q : Pt) :=
  indicator (dist g a r.1 p q ≤ t) * indicator (ordinal (side g) p < j)
def rawPairs (g : Grid) (a : Axis) (r : Window) (t : ℝ) (j : ℕ) :=
  (total (square (side g)) (fun p => total (square (side g)) (fun q =>
    (belowBoth g r p q-belowEither g r p q)*pairWeight g a r t j p q))).toNat

variable {g : Grid} {a : Axis} {r : Window} {t : ℝ} {x y : Pt} {j : ℕ}

theorem pair_le (L U p q : ℝ) :
    indicator (p<U)*indicator (q<U) -
      (1-(1-indicator (p≤L))*(1-indicator (q≤L))) ≤
      indicator (L<p ∧ p<U)*indicator (L<q ∧ q<U) := by
  unfold indicator
  split_ifs <;> grind

theorem pair_eq (L U p q : ℝ) (h₁ : p ≤ L → q < U) (h₂ : q ≤ L → p < U)
    (h : L < U) :
    indicator (p<U)*indicator (q<U) -
      (1-(1-indicator (p≤L))*(1-indicator (q≤L))) =
      indicator (L<p ∧ p<U)*indicator (L<q ∧ q<U) := by
  unfold indicator
  split_ifs <;> grind

theorem d3 (v : OK g a r) (hx : fine (side g) x) (hy : fine (side g) y)
    (ht : 0 ≤ t) (hw : 2*t<width g r) (hm : dist g a r.1 x y ≤ t) :
    belowBoth g r x y-belowEither g r x y =
     indicator (lower g r < val g r x ∧ val g r x < upper g r) *
     indicator (lower g r < val g r y ∧ val g r y < upper g r) := by
  apply pair_eq
  all_goals
    have he := v.geom.dist_le hx hy hm
    unfold width at hw
    try unfold val
    intros
    linarith

theorem total_positive (l : List Pt) (f : Pt → ℕ) :
    total l (fun x => (f x:ℤ)) = ((total l f : ℕ):ℤ) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem filter_total {A : Type} (l : List A) (p : A → Bool) (f : A → ℤ) :
    total (l.filter p) f = total l (fun x => if p x then f x else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a <;> simp [e,ih]

theorem density_formula (g : Grid) (a : Axis) (r : Window) (t : ℝ) (j : ℕ) :
    (density g a r t j : ℤ) =
    total (members g r) (fun p => total (members g r) (pairWeight g a r t j p)) := by
  unfold density
  rw [← total_positive]
  apply total_congr
  intro p _
  unfold pairWeight degree
  by_cases he : ordinal (side g) p < j
  · rw [ite_eq_left he,← total_flag]
    apply total_congr
    intro q _
    simp [indicator,he]
  · rw [ite_eq_right he,total_zero]
    · rfl
    · intro y _;simp [indicator,he]

theorem density_raw (v : OK g a r) (ht : 0 ≤ t) (hw : 2*t<width g r) (j : ℕ) :
    rawPairs g a r t j = density g a r t j := by
  suffices h : total (square (side g)) (fun p => total (square (side g)) (fun q =>
    (belowBoth g r p q-belowEither g r p q)*pairWeight g a r t j p q)) =
    (density g a r t j:ℤ) from by unfold rawPairs;rw [h,Int.toNat_natCast]
  rw [density_formula,members,filter_total]
  apply total_congr
  intro p hp
  have hf := square_mem.mp hp
  have hmain : ∀ q ∈ square (side g),
      (belowBoth g r p q-belowEither g r p q)*pairWeight g a r t j p q =
        if inside g r p then (if inside g r q then pairWeight g a r t j p q else 0) else 0 := by
    intro q hq
    by_cases he : dist g a r.1 p q ≤ t
    · rw [d3 v hf (square_mem.mp hq) ht hw he]
      simp only [inside,indicator,decide_eq_true_eq]
      split_ifs <;> simp
    · simp [pairWeight,indicator,he]
  rw [total_congr _ hmain, filter_total]
  cases he : inside g r p <;> simp
  exact total_zero (by simp)

theorem density_empty (hc : count g r=0) (a : Axis) (t : ℝ) (j : ℕ) :
    rawPairs g a r t j=0 := by
  have outside : ∀ x ∈ square (side g), ¬(lower g r<val g r x ∧ val g r x<upper g r) := by
    intro x hx he
    have hp : x ∈ members g r := member.mpr ⟨square_mem.mp hx,he⟩
    exact Nat.ne_of_gt (List.length_pos_of_mem hp) hc
  have nonpos : ∀ (l : List Pt) (f : Pt → ℤ), (∀ x ∈ l, f x ≤ 0) → total l f ≤ 0 := by
    intro l f
    induction l with
    | nil => simp
    | cons x l ih =>
      intro h; rw [total_cons]
      exact add_nonpos (h _ (by simp)) (ih (fun y hy => h _ (by simp [hy])))
  apply Int.toNat_of_nonpos
  apply nonpos
  intro x hx
  apply nonpos
  intro y _
  have h := pair_le (lower g r) (upper g r) (val g r x) (val g r y)
  have h₀ : indicator (lower g r<val g r x ∧ val g r x<upper g r)=0 := ite_eq_right (outside _ hx)
  rw [h₀,zero_mul] at h
  apply mul_nonpos_of_nonpos_of_nonneg h
  unfold pairWeight indicator
  split_ifs <;> decide

theorem raw_correct (v : OK g a r) (ht : 0 ≤ t)
    (hw : 128*t≤width g r ∨ count g r=0) (j : ℕ) :
    rawPairs g a r t j = density g a r t j := by
  by_cases h : count g r=0
  · rw [density_empty h,density,List.length_eq_zero_iff.mp (show (members g r).length=0 from h)]
    rfl
  · have := hw.resolve_right h
    have := nonempty (Nat.pos_of_ne_zero h)
    exact density_raw v ht (by linarith) _

end RealT4.Det
