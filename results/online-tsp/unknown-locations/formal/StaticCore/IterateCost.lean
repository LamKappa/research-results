import StaticCore.CoefficientWidth

namespace OnlineRTSP.Polytope
def budgetBits (n : Nat) (B r : Rat) := digits n+width B+width r+100
def loopBound (n : Nat) (B r : Rat) :=
  131072*(n+1)*(2*budgetBits n B r+5)*n
def unitBudget (n : Nat) (B r : Rat) (T : Nat) := budgetBits n B r+T
def entryBits (g j : Nat) := 2*g+j*(24*g)

theorem init_width (n : Nat) (B : Rat) :
    width (radiusSq n B) ≤ digits n+2*width B := by
  unfold radiusSq
  have a := width_mul B B
  have b := width_mul (n:Rat) (B*B)
  rw [width_nat] at b;omega

theorem epochs_width (n : Nat) (B r : Rat) :
    epochs n B r ≤ 2*budgetBits n B r+5 := by
  have a := init_width n B
  have b := width_mul r r
  have u := width_div (radiusSq n B) (r*r)
  have z := width_add 1 (radiusSq n B/(r*r))
  have k := order_bound (1+radiusSq n B/(r*r))
  rw [width_one] at z
  unfold budgetBits epochs
  omega

theorem loop_cap (n : Nat) (B r : Rat) : attempts n B r ≤ loopBound n B r :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (epochs_width n B r))

theorem pace_width (n : Nat) : width (pace n) ≤ digits n+15 := by
  have a := width_add (n:Rat) 1
  have b := width_mul 2048 ((n:Rat)+1)
  have d := width_div 1 (2048*((n:Rat)+1))
  rw [width_nat,width_one] at a
  rw [show width 2048=12 by decide +kernel] at b
  rw [width_one] at d
  unfold pace;omega

theorem factor_width (k : Rat) :
    width (growth k) ≤ 2*width k+7 ∧ width (shrink k) ≤ width k+2 := by
  have a := width_mul 16 k
  have b := width_mul (16*k) k
  have c := width_add 1 (16*k*k)
  have d := width_div k 2
  rw [show width 16=5 by decide +kernel] at a
  rw [width_one] at c;rw [width_two] at d
  unfold growth shrink;omega

def ceiling (n j : Nat) (B : Rat) := (2:Rat)^j*radiusSq n B

theorem ceiling_width (n j : Nat) (B : Rat) :
    width (ceiling n j B) ≤ 1+2*j+digits n+2*width B := by
  have a := width_pow 2 j
  rw [width_two] at a
  have b := init_width n B
  have c := width_mul ((2:Rat)^j) (radiusSq n B)
  unfold ceiling;omega

theorem ceiling_nonnegative (n j : Nat) (B : Rat) : 0 ≤ ceiling n j B :=
  Rat.mul_nonneg (Rat.pow_nonneg (by grind)) (initial_nn ..)

theorem shape_diagonal {n j : Nat} {B x h : Rat}
    (hi : x ≤ ceiling n j B) :
    growth (pace n)*x-shrink (pace n)*h*h ≤ ceiling n (j+1) B := by
  have ⟨p,k,_⟩ := pace_bounds n
  have w := sq_order (Rat.le_of_lt p) k
  have z := psquare (pace n)
  have low : 0 ≤ growth (pace n) := by unfold growth;grind
  have upper : growth (pace n) ≤ 2 := by unfold growth;grind
  have f := Rat.mul_le_mul_of_nonneg_left hi low
  have t := Rat.mul_le_mul_of_nonneg_right upper (ceiling_nonnegative n j B)
  have q := Rat.mul_nonneg (show 0 ≤ shrink (pace n) by unfold shrink;grind) (psquare h)
  rw [show ceiling n (j+1) B=2*ceiling n j B by unfold ceiling;rw [Rat.pow_succ];grind]
  grind

theorem bounded_axis {r B x : Rat} {j n T : Nat} (rp : 0 < r) (t : j ≤ T)
    (bound : mag (snap (pace n*r) x) ≤ ceiling n j B + 1 + pace n*r) :
    width (snap (pace n*r) x) ≤ 8*unitBudget n B r T := by
  have p := Rat.mul_pos (pace_bounds n).1 rp
  have w := mul_magnitude (n:=(x/(pace n*r)).floor) p bound
  have d := width_mul (pace n) r
  have b := pace_width n
  have c := ceiling_width n j B
  have v := width_add (ceiling n j B) 1
  rw [width_one] at v
  have u := width_add (ceiling n j B+1) (pace n*r)
  unfold unitBudget budgetBits snap
  omega

variable {I : Type} {l : List I} {r B : Rat} {T j : Nat}
structure Sized (l : List I) (B r : Rat) (T j : Nat) (a : Ellipsoid I) : Prop where
  outer : ∀ i ∈ l, a.shape i i ≤ ceiling l.length j B
  center : ∀ i ∈ l, width (a.center i) ≤ entryBits (unitBudget l.length B r T) j
  shape : ∀ i ∈ l, ∀ k ∈ l, width (a.shape i k) ≤ entryBits (unitBudget l.length B r T) j

theorem sized_start [DecidableEq I] (l : List I) (B r : Rat) (T : Nat) :
    Sized l B r T 0 (initial I l.length B) := by
  have h : width (radiusSq l.length B) ≤ 2*unitBudget l.length B r T := by
    have := init_width l.length B
    unfold unitBudget budgetBits;omega
  have c := width_pos (radiusSq l.length B)
  constructor
  · intro i _
    simp only [initial,scalar,ite_true,ceiling,Rat.pow_zero,Rat.one_mul]
    exact Rat.le_refl
  · intro i _
    change width 0 ≤ _
    rw [width_zero,entryBits,Nat.zero_mul];omega
  · intro i _ k _
    simp only [initial,scalar,entryBits,Nat.zero_mul]
    split
    · omega
    · rw [width_zero];omega

end OnlineRTSP.Polytope
