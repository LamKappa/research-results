import Candidate.Hinge
namespace OnlineRTSP.Deterministic

structure Wing where
  low : Rat
  high : Rat
  t : Rat
  e : Rat
  a : Rat
  k : Rat
  openY : Bool

def Wing.Ok (z : Wing) :=
  z.high ≤ z.t ∧ 0 < z.e ∧ 0 ≤ z.a ∧ z.a ≤ 1 ∧ 0 ≤ z.k ∧
  (z.openY = true → z.e=1)

def Wing.legal (z : Wing) (x y : Rat) :=
  z.low ≤ x ∧ x ≤ z.high ∧ 0 ≤ y ∧ y ≤ x ∧ (z.openY = false → y = 0)

def Wing.corner (z : Wing) (x y : Rat) :=
  if z.openY then Knot z.low z.high (z.t/2) x ∧ YEdge z.t x y
  else Knot z.low z.high (z.t/z.e) x ∧ y = 0

def Wing.factor (z : Wing) : Point := quad 1 z.k (1-z.a) z.a
def Wing.need (z : Wing) (x y : Rat) := z.a*(z.t-z.e*x-y)
def Wing.extreme (z : Wing) (x y : Rat) (p : Point) :=
  z.corner x y ∧ AxisVertex z.factor (z.need x y) p

theorem Wing.peak {z : Wing} (ok : z.Ok) {x y : Rat} (leg : z.legal x y) (p q r : Rat) :
    ∃ x' y', z.corner x' y' ∧ hinge p q r z.t z.e x y ≤ hinge p q r z.t z.e x' y' := by
  obtain ⟨hi,pos,_,_,_,openE⟩ := ok
  obtain ⟨l,h,n,b,k⟩ := leg
  cases e : z.openY with
  | false =>
    obtain rfl := k e
    obtain ⟨w,c,g⟩ := locked_peak p q r z.t pos l h
    exact ⟨w,0,by simp [corner,e,c],g⟩
  | true =>
    obtain ⟨u,v,c,d,g⟩ := free_peak p q r n b l h hi
    rw [openE e]
    exact ⟨u,v,by simp [corner,e,c,d],g⟩

theorem Wing.facts {z : Wing} (ok : z.Ok) :
    0 < z.factor 0 ∧ (∀ i, 0 ≤ z.factor i) := by
  obtain ⟨_,_,lo,hi,k,_⟩ := ok
  refine ⟨by unfold factor;simp;grind, ?_⟩
  intro i
  rcases choices i with rfl|rfl|rfl|rfl <;>simp only [factor,qa,qb,qc,qd] <;>grind

theorem axis_param {f u : Point} {c : Rat} (hf : 0 < f 0) (h : AxisVertex f c u) :
    ∃ i, 0 < f i ∧ u = unitAt i (max 0 c / f i) := by
  rcases h with ⟨k,rfl⟩|⟨k,i,l,rfl⟩
  · refine ⟨0,hf,?_⟩
    have e : max 0 c = 0 := by grind
    rw [e]
    funext j
    unfold unitAt put
    split <;> grind
  · have e : max 0 c = c := by grind
    exact ⟨i,l,by rw [e]⟩

theorem param_axis {f : Point} (c : Rat) {i : Index} (h : 0 < f i) :
    AxisVertex f c (unitAt i (max 0 c / f i)) := by
  by_cases k : c ≤ 0
  · left
    have e : max 0 c = 0 := by grind
    refine ⟨k,?_⟩
    rw [e]
    funext j
    unfold unitAt put
    split <;> grind
  · have e : max 0 c = c := by grind
    exact .inr ⟨by grind,i,h,by rw [e]⟩

theorem Wing.score_unit {z : Wing} (ok : z.Ok) (p q : Rat) (v : Point)
    (i : Index) (x y : Rat) :
    p*x+q*y+dot v (unitAt i (max 0 (z.need x y) / z.factor i)) =
      hinge p q (v i*z.a/z.factor i) z.t z.e x y := by
  have a := ok.2.2.1
  have nonneg (u : Rat) : max 0 (z.a*u) = z.a*max 0 u := by
    by_cases e : 0 ≤ u
    · have b := Rat.mul_nonneg a e
      have r : max 0 u = u := by grind
      have s : max 0 (z.a*u) = z.a*u := by grind
      rw [r,s]
    · have h := Rat.mul_le_mul_of_nonneg_left (show u ≤ 0 by grind) a
      have r : max 0 u = 0 := by grind
      have s : max 0 (z.a*u) = 0 := by grind
      rw [r,s];grind
  rw [dot_unit,need,nonneg,hinge]
  grind

/-- For an arbitrary linear form choose a corner that is at least as bad as
    the given feasible point. Dependence of the chosen corner on the form is
    permitted here. It does not choose a vehicle decision. -/
theorem Wing.support {z : Wing} (ok : z.Ok) {x y : Rat} (leg : z.legal x y)
    {s v : Point} (nn : ∀ i, 0 ≤ s i) (cost : z.need x y ≤ dot z.factor s)
    (slope : ∀ i, v i ≤ 0) (p q : Rat) :
    ∃ x' y' s', z.extreme x' y' s' ∧
      p*x+q*y+dot v s ≤ p*x'+q*y'+dot v s' := by
  obtain ⟨f,fn⟩ := facts ok
  obtain ⟨u,c,h⟩ := axis_support f nn cost fn slope
  obtain ⟨i,pi,rfl⟩ := axis_param f c
  obtain ⟨x',y',k,m⟩ := peak ok leg p q (v i*z.a/z.factor i)
  rw [← score_unit ok p q v i x y, ← score_unit ok p q v i x' y'] at m
  exact ⟨_,_,_,⟨k,param_axis _ pi⟩,Rat.le_trans (by grind) m⟩

end OnlineRTSP.Deterministic
