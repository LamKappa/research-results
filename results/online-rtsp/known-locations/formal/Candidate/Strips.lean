import Candidate.Footprint
import Candidate.DecisionTree
namespace OnlineRTSP.Deterministic

inductive Strip where
  | all
  | early
  | late
  deriving DecidableEq

def Strip.contains (b : Rat) (x : Rat) : Strip → Prop
  | .all => 0 ≤ x
  | .early => 0 ≤ x ∧ x ≤ b
  | .late => b ≤ x

def Strip.bases (b : Rat) (x : Rat) : Strip → Prop
  | .all => x=0
  | .early => x=0 ∨ x=b
  | .late => x=b

theorem Strip.positive {b x : Rat} (hb : 0 ≤ b) {u : Strip} (h : u.bases b x) : 0 ≤ x := by
  cases u <;> simp only [bases] at h <;> grind

theorem Strip.support {b x v : Rat} {u : Strip} (h : u.contains b x)
    (d : u ≠ .early → v ≤ 0) : ∃ x', u.bases b x' ∧ v*x ≤ v*x' := by
  cases u with
  | all =>
    have hv := d (by decide)
    have e := Rat.mul_le_mul_of_nonneg_right hv (show 0 ≤ x from h)
    exact ⟨0,rfl,by grind⟩
  | early =>
    obtain ⟨l,r⟩ := h
    by_cases f : 0 ≤ v
    · exact ⟨b,.inr rfl,Rat.mul_le_mul_of_nonneg_left r f⟩
    · have e := Rat.mul_le_mul_of_nonneg_right (show v ≤ 0 by grind) l
      exact ⟨0,.inl rfl,by grind⟩
  | late =>
    have hv := d (by decide)
    have e := Rat.mul_le_mul_of_nonneg_left (show b ≤ x from h) (show 0 ≤ -v by grind)
    exact ⟨b,rfl,by grind⟩

def aStrip (n : Nat) := if n=3 then Strip.early else if n=4 then Strip.late else Strip.all
def sStrip (n : Nat) := if n=0 then Strip.all else if n=2 then Strip.late else Strip.early

theorem inside_strips {n fee : Nat} {A sigma : Rat} (h : Inside n sigma A fee)
    (a : 0 ≤ A) (s : 0 ≤ sigma) :
    (aStrip n).contains (2/100) A ∧ (sStrip n).contains (12/1000) sigma ∧
      (aStrip n ≠ .all → fee=0) := by
  unfold Inside at h
  split at h <;> simp [sStrip,aStrip,Strip.contains] <;> grind

def dropFirst (u : Strip) (v : Point) (b : Rat) : Point :=
  put v 1 (match u with
    | .all => v 1
    | .early => 0
    | .late => v 1 - b)

def residual (u : Strip) (v : Point) : Point :=
  put v 1 (if u = .early then 0 else v 1)

theorem drop_nonneg {b : Rat} {u : Strip} {s : Point} (pos : ∀ i, 0 ≤ s i)
    (h : u.contains b (s 1)) (i : Index) : 0 ≤ dropFirst u s b i := by
  have c := pos i
  cases u <;> simp only [Strip.contains] at h <;> simp only [dropFirst,put] <;> grind

theorem drop_cost {b : Rat} {u : Strip} {s f : Point} (flat : u ≠ .all → f 1 = 0) :
    dot f s = dot f (dropFirst u s b) := by
  unfold dropFirst;rw [dot_put]
  cases u <;> grind

theorem drop_slope {u : Strip} {v : Point} (d : ∀ i, (i≠1 ∨ u ≠ .early) → v i ≤ 0) :
    ∀ i, residual u v i ≤ 0 := by
  intro i
  unfold residual put
  by_cases t : i=1
  · subst i;split <;> try contradiction
    split
    · exact Rat.le_refl
    · exact d _ (.inr (by assumption))
  · rw [ite_eq_right t]; exact d i (.inl t)

theorem drop_charge {u : Strip} {b : Rat} {s : Point}
    (h : u.contains b (s 1)) (v : Point) :
    ∃ a, u.bases b a ∧ dot v s ≤ dot (residual u v) (dropFirst u s b) + v 1*a := by
  cases u with
  | all =>
    refine ⟨0,rfl,?_⟩
    simp only [residual,dropFirst,put,dot]
    simp;grind
  | late =>
    refine ⟨b,rfl,?_⟩
    simp [residual,dropFirst,put,dot]
    grind
  | early =>
    obtain ⟨a,b,e⟩ := Strip.support (v:=v 1) h (by intro he;exact absurd rfl he)
    refine ⟨a,b,?_⟩
    simp [residual,dropFirst,put,dot]
    grind

theorem extreme_fixed {z : Wing} {x y : Rat} {s : Point} {u : Strip}
    (h : z.extreme x y s) (flat : u ≠ .all → z.k=0) (v : Point) :
    dot (residual u v) s = dot v s := by
  rw [residual,dot_swap,dot_put,dot_swap]
  by_cases e : u = .early
  · subst u
    have k := flat (by decide)
    have a : s 1=0 := by
      rcases h.2 with ⟨_,rfl⟩|⟨_,i,ii,rfl⟩
      · rfl
      · have ne : (1 : Index) ≠ i := by
          intro eq;subst i;rw [Wing.factor,qb,k] at ii;grind
        exact ite_eq_right ne
    rw [a];grind
  · simp [e];grind

theorem strip_support {z : Wing} (ok : z.Ok) {x y : Rat} (leg : z.legal x y)
    {s v : Point} (nn : ∀ i, 0 ≤ s i) (cost : z.need x y ≤ dot z.factor s)
    {u : Strip} {b : Rat} (win : u.contains b (s 1)) (flat : u ≠ .all → z.k=0)
    (slope : ∀ i, (i≠1 ∨ u ≠ .early) → v i ≤ 0) (p q : Rat) :
    ∃ x' y' s' a, z.extreme x' y' s' ∧ u.bases b a ∧
      p*x+q*y+dot v s ≤ p*x'+q*y'+dot v s' + v 1*a := by
  have fh : u ≠ .all → z.factor 1 = 0 := by rw [Wing.factor,qb];exact flat
  rw [drop_cost (b:=b) fh] at cost
  obtain ⟨a,ba,vc⟩ := drop_charge win v
  obtain ⟨x',y',s',hs',hc⟩ :=
    Wing.support ok leg (drop_nonneg nn win) cost (drop_slope slope) p q
  rw [extreme_fixed hs' flat] at hc
  exact ⟨x',y',s',a,hs',ba,by grind⟩

end OnlineRTSP.Deterministic
