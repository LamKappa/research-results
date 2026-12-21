import Word3.ChordCost

/-! Variance deduction from the three projected chords. The cyclic
order is A,C,B. The lengths a,b,c are opposite the three vertices.
u,v,w measure distances in the tangent cone. -/
noncomputable section
namespace Word3.Price

def psi (i j k x y z : ℝ) := i*j*k*((x+y+z)^2 - 2*(x^2 + y^2 + z^2))/4

def V (a b c i j k x y z e : ℝ) :=
  y*j*(z*k)*a^2 + z*k*(x*i)*b^2 + x*i*(y*j)*c^2 - e*psi i j k x y z

def gap (x y z : ℝ) := (y+z-x)/2

theorem accounting (a b c u v w A B C i j k x y z e : ℝ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    V a b c i j k x y z e -
    (y*j*(z*k)*u^2 + z*k*(x*i)*v^2 + x*i*(y*j)*w^2 - (x*i*A+y*j*B+z*k*C)) =
      i*j*(gap z x y)^2*(c^2-w^2) + gap z x y*(loss a b c u v w A B (z*k) i j k e) +
      j*k*(gap x y z)^2*(a^2-u^2) + gap x y z*(loss b c a v w u B C (x*i) j k i e) +
      k*i*(gap y z x)^2*(b^2-v^2) + gap y z x*(loss c a b w u v C A (y*j) k i j e) := by
  unfold V psi gap loss
  field_simp
  ring

structure Geometry (a b c i j k f g h r s t : ℝ) : Prop where
  projected :
    ∃ u v w A B C : ℝ, 0 ≤ u ∧ u ≤ a ∧ 0 ≤ v ∧ v ≤ b ∧ 0 ≤ w ∧ w ≤ c ∧
      f*r^2+g*s^2+h*t^2 =
          g*h*u^2 + h*f*v^2 + f*g*w^2 - (f*A+g*B+h*C) ∧
      Chord u v w A B h i j ∧ Chord v w u B C f j k ∧ Chord w u v C A g k i

theorem variance {a b c e x y z i j k r s t : ℝ}
    (he : 0 ≤ e) (hs : a+b+c = 2+e)
    (ei : i = 2*a-e) (ej : j = 2*b-e) (ek : k = 2*c-e)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h0 : 0 ≤ gap x y z) (h1 : 0 ≤ gap y z x) (h2 : 0 ≤ gap z x y)
    (data : Geometry a b c i j k (x*i) (y*j) (z*k) r s t) :
    x*i*r^2+y*j*s^2+z*k*t^2 ≤ V a b c i j k x y z e := by
  obtain ⟨u,v,w,A,B,C,hu,ua,hv,vb,hw,wc,E,c2,c0,c1⟩ := data.projected
  have L2 := loss_ge hw ua vb wc (mul_pos hz hk) he hs ei ej ek hi hj hk c2
  have L0 := loss_ge hu vb wc ua (mul_pos hx hi) he
    (show b+c+a = 2+e by linarith) ej ek ei hj hk hi c0
  have L1 := loss_ge hv wc ua vb (mul_pos hy hj) he
    (show c+a+b = 2+e by linarith) ek ei ej hk hi hj c1
  have Ha := sub_nonneg.mpr (pow_le_pow_left₀ hu ua 2)
  have Hb := sub_nonneg.mpr (pow_le_pow_left₀ hv vb 2)
  have Hc := sub_nonneg.mpr (pow_le_pow_left₀ hw wc 2)
  rw [E, ← sub_nonneg, accounting _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hj hk]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg (by positivity) Hc) (mul_nonneg h2 L2))
    (mul_nonneg (by positivity) Ha)) (mul_nonneg h0 L0))
    (mul_nonneg (by positivity) Hb)) (mul_nonneg h1 L1)

end Word3.Price
