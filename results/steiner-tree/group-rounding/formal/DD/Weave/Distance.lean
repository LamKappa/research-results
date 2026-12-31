import DD.Weave.Stripe
import DD.Late.Simultaneous
import DD.Tile.Height

namespace DD.Weave
open KSum Twig Clock Price Early Tile
noncomputable section

def face (u v : ℝ) := (u-v)/2
def top (u v : ℝ) := u-face u v
def over (x w : ℝ) := max 0 (w-x)
def excess (x w : ℝ) := over x w/2

theorem over0 (x w : ℝ) : 0 ≤ over x w := le_max_left ..
theorem excess0 (x w : ℝ) : 0 ≤ excess x w := div_nonneg (over0 ..) (by norm_num)

variable {V : Type}
theorem arm_eq (t : BTree V) (w : ℝ) :
    w = face (Late.near t w) (slack t w) + excess t.near w ∧
    t.near = top (Late.near t w) (slack t w) - excess t.near w := by
  unfold top face Late.near slack remain excess over
  simp only [max_def];split_ifs <;> constructor <;> linarith

theorem short_length (t : BTree V) (w : ℝ) :
    w = min w t.near + over t.near w ∧ t.near = slack t w + min w t.near := by
  simp only [over,slack,remain,min_def,max_def];split_ifs <;> constructor <;> linarith

theorem exact_length (t : BTree V) (w : ℝ) (z : 0 < slack t w) :
    excess t.near w = 0 := by
  have e : 0 < t.near-w := (lt_max_iff.mp z).resolve_left (lt_irrefl _)
  rw [excess,over,max_eq_left (by linarith),zero_div]

theorem cap0 {x w : ℝ} (a : 0 ≤ x) (b : 0 ≤ w) :
    0 ≤ min w x ∧ 0 ≤ x-min w x ∧ min w x ≤ x :=
  ⟨le_min b a,sub_nonneg.mpr (min_le_right ..),min_le_right ..⟩

theorem arm_floor {t : BTree V} {w : ℝ} (h : t.Nonneg) (n : 0 ≤ w) :
    0 ≤ face (Late.near t w) (slack t w) ∧
    face (Late.near t w) (slack t w) ≤ top (Late.near t w) (slack t w) ∧
    top (Late.near t w) (slack t w) ≤ Late.near t w := by
  have l : 0 ≤ slack t w := le_max_left ..
  have u := Late.slack_bound h n
  unfold top face Late.near
  constructor
  · linarith
  constructor <;> linarith

theorem chord_unit (k : ℕ) (c : Line) {x : ℝ} (h : 0 ≤ x) (g : ℝ) :
    fee k c x 0 (g*x) = fee k c 1 0 g * x := by
  unfold fee
  rw [show (c.a:ℝ)*0+c.b*(g*x)+c.c*x = ((c.a:ℝ)*0+c.b*g+c.c*1)*x by ring,
      abs_mul,abs_of_nonneg h,mul_assoc]

theorem turn_unit {x : ℝ} (h : 0 ≤ x) (g : ℝ) (j : ℕ) :
    Tile.turn j x 0 (g*x) = Tile.turn j 1 0 g * x := by
  simp only [Tile.turn,chord_unit _ _ h]
  ring

theorem at_unit {x : ℝ} (h : 0 ≤ x) (g : ℝ) (k j : ℕ) :
    Tile.price k x 0 + (if j<6 then Tile.turn j x 0 (g*x) else 0) =
      (Tile.price k 1 0 + if j<6 then Tile.turn j 1 0 g else 0)*x := by
  rw [zero_price _ h,zero_price _ zero_le_one,turn_unit h]
  split <;> ring

def priceAt (k j : ℕ) (x r g : ℝ) :=
  Tile.price k x r + if j<6 then Tile.turn j x r (g*x) else 0

theorem long_saving {x w g : ℝ} {k j : ℕ} (hk : k < 58)
    (h : 0 ≤ x) (l : (Tile.low j:ℝ) ≤ g) (r : g ≤ roof j) :
    priceAt k j (w+x) (max 0 (x-w)) g ≤
    priceAt k j (x+min w x) (x-min w x) g + over x w/20 := by
  rcases le_total w x with e|e
  · rw [min_eq_left e,max_eq_right (sub_nonneg.mpr e),over,
        max_eq_left (sub_nonpos.mpr e),add_comm w x,zero_div,add_zero]
  · rw [min_eq_right e,max_eq_left (sub_nonpos.mpr e),sub_self,over,
        max_eq_right (sub_nonneg.mpr e)]
    unfold priceAt
    rw [at_unit (by linarith : 0 ≤ w+x),at_unit (by linarith : 0 ≤ x+x)]
    have upper := long_price hk zero_le_one (j:=j) (q:=g) (by simpa using l) (by simpa using r)
    linarith only [mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr e)]

end
end DD.Weave
