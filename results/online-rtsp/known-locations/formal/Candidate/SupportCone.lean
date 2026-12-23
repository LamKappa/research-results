import Candidate.Simplex
namespace OnlineRTSP.Deterministic

def unitAt (i : Index) (x : Rat) : Point := put (fun _ => 0) i x

theorem dot_unit (v : Point) (i : Index) (x : Rat) :
    dot v (unitAt i x) = v i*x := by
  rw [unitAt,dot_put]
  unfold dot
  grind

theorem four_max (f : Point) : ∃ j, ∀ i, f i ≤ f j := by
  by_cases h : f 0 ≤ f 1
  · by_cases k : f 1 ≤ f 2
    · by_cases l : f 2 ≤ f 3
      · exact ⟨3,fun i => by rcases choices i with rfl|rfl|rfl|rfl <;> grind⟩
      · exact ⟨2,fun i => by rcases choices i with rfl|rfl|rfl|rfl <;> grind⟩
    · by_cases l : f 1 ≤ f 3
      · exact ⟨3,fun i => by rcases choices i with rfl|rfl|rfl|rfl <;> grind⟩
      · exact ⟨1,fun i => by rcases choices i with rfl|rfl|rfl|rfl <;> grind⟩
  · by_cases k : f 0 ≤ f 2
    · by_cases l : f 2 ≤ f 3
      · exact ⟨3,fun i => by rcases choices i with rfl|rfl|rfl|rfl <;> grind⟩
      · exact ⟨2,fun i => by rcases choices i with rfl|rfl|rfl|rfl <;> grind⟩
    · by_cases l : f 0 ≤ f 3
      · exact ⟨3,fun i => by rcases choices i with rfl|rfl|rfl|rfl <;> grind⟩
      · exact ⟨0,fun i => by rcases choices i with rfl|rfl|rfl|rfl <;> grind⟩

theorem dot_mono {v w p : Point} (nonnegative : ∀ i, 0 ≤ p i)
    (h : ∀ i, v i ≤ w i) : dot v p ≤ dot w p := by
  have u (i) := Rat.mul_le_mul_of_nonneg_right (h i) (nonnegative i)
  have a:=u 0;have b:=u 1;have c:=u 2;have d:=u 3
  unfold dot
  grind

theorem dot_bound {p : Point} (f : Point) (nonnegative : ∀ i, 0 ≤ p i) :
    ∃ j, dot f p ≤ f j * total p := by
  obtain ⟨j,h⟩ := four_max f
  have g := dot_mono (w:=fun _ => f j) nonnegative h
  exact ⟨j,by unfold dot total at *;grind⟩

theorem mix_bound {w : Point} (f : Point) (b : Simplex) (hw : Weights w) :
    ∃ i, dot f (mix w b) ≤ dot f (b i) := by
  obtain ⟨i,h⟩ := dot_bound (fun i => dot f (b i)) hw.1
  rw [hw.2] at h
  refine ⟨i,?_⟩
  simp only [mix,dot] at *
  grind

theorem ratio_exists (p : Point) (ok : Index → Prop) (pos : ok 0) :
    ∃ j, ok j ∧ ∀ i, ok i → p i ≤ p j := by
  classical
  let choose := fun i => if ok i then i else (0 : Index)
  obtain ⟨j,h⟩ := four_max (fun i => p (choose i))
  refine ⟨choose j,by unfold choose;split <;> assumption,?_⟩
  intro i hi
  simpa only [choose, hi, ite_true] using h i

/-- The support of an orthant cut by one covering halfspace. For nonpositive
    objective slopes an extreme point dominates any particular feasible point.
    Positive requirements are never divided by a zero coefficient. -/
def AxisVertex (f : Point) (c : Rat) (p : Point) :=
  (c ≤ 0 ∧ p = fun _ => 0) ∨
  (0 < c ∧ ∃ i, 0 < f i ∧ p = unitAt i (c / f i))

theorem axis_support {f p v : Point} {c : Rat} (f0 : 0 < f 0)
    (hp : ∀ i, 0 ≤ p i) (cost : c ≤ dot f p)
    (fn : ∀ i, 0 ≤ f i) (slopes : ∀ i, v i ≤ 0) :
    ∃ u, AxisVertex f c u ∧ dot v p ≤ dot v u := by
  by_cases g : c ≤ 0
  · have h := dot_mono (w:=fun _ => 0) hp slopes
    exact ⟨_,.inl ⟨g,rfl⟩,by simpa [dot] using h⟩
  have pc : 0 < c := by grind
  obtain ⟨j,jpos,r⟩ := ratio_exists (fun i => v i / f i) (fun i => 0 < f i) f0
  let rho := v j / f j
  have ref : rho * f j = v j := Rat.div_mul_cancel (Rat.ne_of_gt jpos)
  have dec : rho ≤ 0 := by
    apply Rat.le_of_mul_le_mul_right _ jpos
    have := slopes j
    grind
  have upper (i) : v i ≤ rho * f i := by
    by_cases k : 0 < f i
    · have u : v i / f i ≤ rho := r i k
      have x := Rat.mul_le_mul_of_nonneg_right u (fn i)
      rwa [Rat.div_mul_cancel (Rat.ne_of_gt k)] at x
    · have := fn i
      have := slopes i
      have eq : f i = 0 := by grind
      rw [eq];grind
  have d := dot_mono hp upper
  have u := Rat.mul_le_mul_of_nonneg_left cost (show 0 ≤ -rho by grind)
  have e : (c/f j)*f j = c := Rat.div_mul_cancel (Rat.ne_of_gt jpos)
  have er : rho*c = v j*(c/f j) := by
    calc
      _ = rho*((c/f j)*f j) := congrArg (rho * ·) e.symm
      _ = (rho*f j)*(c/f j) := by grind
      _ = _ := by rw [ref]
  refine ⟨_,.inr ⟨pc,j,jpos,rfl⟩,?_⟩
  rw [dot_unit,← er]
  unfold dot at *
  grind

end OnlineRTSP.Deterministic
