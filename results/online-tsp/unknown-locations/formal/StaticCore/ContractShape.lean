import StaticCore.Sandwich
namespace OnlineRTSP.Polytope

def growth (k : Rat) := 1+16*k*k
def shrink (k : Rat) := k/2

theorem px {x y : Rat} (a : 0 ≤ x) (b : x ≤ y) {u v : Rat} (c : 0 ≤ u) (d : u ≤ v) :
    x*u ≤ y*v :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right b c)
    (Rat.mul_le_mul_of_nonneg_left d (Rat.le_trans a b))

theorem on_center {k u : Rat} (p : 0 ≤ k) (b : k ≤ 1/8) (q : 0 ≤ u) (r : u ≤ 1) :
    (1-k*u)*(1-k*u)+shrink k*u*u ≤ 1 ∧
    0 ≤ 2*k*(1-k*u)-2*shrink k*u ∧
    2*k*(1-k*u)-2*shrink k*u ≤ 2*k := by
  have v := Rat.mul_nonneg p q
  have l := Rat.mul_le_mul_of_nonneg_left r p
  have m := Rat.mul_le_mul_of_nonneg_left (show k*u ≤ 1/8 by grind) v
  have w := Rat.mul_le_mul_of_nonneg_left r v
  have y := Rat.mul_le_mul_of_nonneg_left l p
  have z := Rat.mul_le_mul_of_nonneg_right b p
  have nn := Rat.mul_nonneg p v
  unfold shrink
  grind

theorem bound_cross (t R : Rat) {d k : Rat} (a : 0 ≤ d) (b : d ≤ 2*k) :
    d*t*R ≤ 8*k*k*t*t+R*R/8 := by
  by_cases e : t*R ≤ 0
  · have v := Rat.mul_le_mul_of_nonneg_left e a
    have h := psquare (k*t);have w := psquare R
    grind
  · have v := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ t*R by grind)
    have h := psquare (8*k*t-R)
    grind

theorem shifted_square {k u : Rat} (p : 0 ≤ k) (b : k ≤ 1/8) (q : 0 ≤ u) (r : u ≤ 1)
    (t R : Rat) :
    (t+k*(R-u*t))*(t+k*(R-u*t))+shrink k*(R-u*t)*(R-u*t) ≤
      t*t+8*k*k*t*t+R*R/4 := by
  obtain ⟨a,c,e⟩ := on_center p b q r
  have center := Rat.mul_le_mul_of_nonneg_right a (psquare t)
  have cross := bound_cross t R c e
  have n := Rat.mul_le_mul_of_nonneg_left b p
  have w : k*k+shrink k ≤ 1/8 := by unfold shrink;grind
  have endR := Rat.mul_le_mul_of_nonneg_right w (psquare R)
  grind

theorem drop_estimate {k u Q t H e : Rat}
    (p : 0 ≤ k) (b : k ≤ 1/8) (q : 0 ≤ u) (r : u ≤ 1)
    (old : t*t ≤ Q) (res : (H+u*t-e)*(H+u*t-e) ≤ Q-t*t)
    (perturbation : e*e ≤ k*k*Q) :
    (t+k*H)*(t+k*H) ≤ growth k*Q-shrink k*H*H := by
  have z := psquare (H+u*t-e-e)
  have c : (H+u*t)*(H+u*t) ≤ 2*(Q-t*t)+2*k*k*Q := by grind
  have h := shifted_square p b q r t (H+u*t)
  rw [show H+u*t-u*t=H by grind] at h
  have w := Rat.mul_le_mul_of_nonneg_left old (psquare k)
  have m := Rat.mul_nonneg (psquare k) (psquare t)
  unfold growth
  grind

theorem support_schur {I : Type} {l : List I} {q : Matrix I} {y : Vec I} (z v : Vec I)
    (sym : symmetric q)
    (support : ∀ x, dot l x y*dot l x y ≤ quad l q x) :
    (form l q z v-dot l z y*dot l v y)*(form l q z v-dot l z y*dot l v y) ≤
      (quad l q z-dot l z y*dot l z y)*quad l q v := by
  have p : PSD l (adjust q 1 1 y) := by
    intro x;rw [quad_adjust];have := support x;grind
  have u := covariance_sq (symmetric_adjust sym 1 1 y) p z v
  have n := p z
  have d : quad l (adjust q 1 1 y) v ≤ quad l q v := by rw [quad_adjust];have := psquare (dot l v y);grind
  have g := Rat.le_trans u (Rat.mul_le_mul_of_nonneg_left d n)
  simp only [adjust_expansion,quad_adjust,Rat.one_mul] at g
  exact g

end OnlineRTSP.Polytope
