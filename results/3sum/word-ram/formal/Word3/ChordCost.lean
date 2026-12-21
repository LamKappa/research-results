import Word3.ConePoly
import Mathlib.Tactic.FieldSimp

/-! Algebraic cost of the chord projection. A nonnegative loss of a
squared distance is charged only up to the excess above perimeter two.
The distances at the two successive contractions need not coincide. -/
noncomputable section
namespace Word3.Price

theorem trunc_loss {s a e : ℝ} (hn : 0 ≤ a) (ha : a ≤ s) :
    (2*s-e) * min (s-a) e ≤ s^2-a^2 := by
  rcases le_total (s-a) e with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    have le : a ≤ s-e := by linarith
    nlinarith [mul_self_le_mul_self hn le]

theorem clipped_sum {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (h : e ≤ a+b+c) : e ≤ min a e + min b e + min c e := by
  simp only [min_def]
  split_ifs <;> linarith

/-- The input of one instance is the pair of shortened lengths returned
by the geometric projection in Liu, sparse modular listing, (B.1).
The scale μ is the mass at the opposite vertex. -/
def Chord (u v w A B μ i j : ℝ) : Prop :=
  ∃ r s : ℝ, 0 ≤ r ∧ r ≤ v ∧ 0 ≤ s ∧ s ≤ u ∧ r+s+w ≤ 2 ∧
    i*(v^2-2*A/μ) + j*(u^2-2*B/μ) ≤ i*r^2 + j*s^2

/-- Defect left after charging the common perimeter excess. -/
def loss (a b c u v w A B μ i j k e : ℝ) :=
  i*A+j*B - μ/2*i*j*(e -
    ((a^2-u^2)/i + (b^2-v^2)/j + (c^2-w^2)/k))

theorem loss_ge {a b c u v w A B μ i j k e : ℝ}
    (hw : 0 ≤ w) (ua : u ≤ a) (vb : v ≤ b) (wc : w ≤ c)
    (hm : 0 < μ) (he : 0 ≤ e) (hs : a + b + c = 2 + e)
    (ei : i = 2*a-e) (ej : j = 2*b-e) (ek : k = 2*c-e)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (ch : Chord u v w A B μ i j) :
    0 ≤ loss a b c u v w A B μ i j k e := by
  obtain ⟨r,s,hr,hrv,hs0,hsu,per,pr⟩ := ch
  have one : k * min (c-w) e ≤ c^2-w^2 := ek.symm ▸ trunc_loss hw wc
  have two : i * min (a-s) e ≤ a^2-s^2 := ei.symm ▸ trunc_loss hs0 (hsu.trans ua)
  have three : j * min (b-r) e ≤ b^2-r^2 := ej.symm ▸ trunc_loss hr (hrv.trans vb)
  have sum := clipped_sum (sub_nonneg.mpr (hsu.trans ua))
    (sub_nonneg.mpr (hrv.trans vb)) (sub_nonneg.mpr wc) he (by linarith)
  have lk : min (c-w) e ≤ (c^2-w^2)/k :=
    (le_div_iff₀ hk).mpr (by rwa [mul_comm])
  have cut : i*j*(e-(c^2-w^2)/k) ≤ i*(b^2-r^2)+j*(a^2-s^2) := by
    have h1 := mul_le_mul_of_nonneg_left (show e-(c^2-w^2)/k ≤ min (a-s) e + min (b-r) e
      by linarith only [sum, lk]) (mul_pos hi hj).le
    linarith only [h1, mul_le_mul_of_nonneg_left two hj.le, mul_le_mul_of_nonneg_left three hi.le]
  have pr' : μ*(i*v^2+j*u^2)-2*(i*A+j*B) ≤ μ*(i*r^2+j*s^2) := by
    field_simp at pr
    linarith only [pr]
  have key : 2 * loss a b c u v w A B μ i j k e =
      2*(i*A+j*B) - μ*(i*j*(e-(c^2-w^2)/k)-j*(a^2-u^2)-i*(b^2-v^2)) := by
    unfold loss
    field_simp
    ring
  linarith only [key, pr',mul_le_mul_of_nonneg_left cut hm.le]

end Word3.Price
