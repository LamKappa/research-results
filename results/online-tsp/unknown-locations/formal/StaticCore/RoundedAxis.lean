import StaticCore.ContractShape
namespace OnlineRTSP.Polytope
variable {I : Type}

def snap (step x : Rat) := ((x/step).floor:Rat)*step

theorem snap_error {u : Rat} (h : 0 < u) (x : Rat) : mag (snap u x-x) ≤ u := by
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.floor_le (x/u)) (Rat.le_of_lt h)
  have b := Rat.mul_lt_mul_of_pos_right (Rat.lt_floor_add_one (x/u)) h
  rw [Rat.div_mul_cancel (Rat.ne_of_gt h)] at a
  rw [Rat.intCast_add,Rat.div_mul_cancel (Rat.ne_of_gt h)] at b
  unfold mag snap;grind

def axis (l : List I) (q : Matrix I) (v : Vec I) (s step : Rat) : Vec I :=
  fun i => snap step (mv l q v i/s)

def approximates (l : List I) (q : Matrix I) (v h : Vec I) (s k : Rat) :=
  ∀ z, let e := dot l z h-form l q z v/s
       e*e ≤ k*k*quad l q z

theorem rounding {l : List I} {q : Matrix I} {k r : Rat}
    (hp : 0 < k) (pr : 0 < r) (big : thick l r q) (v : Vec I) (s : Rat) :
    approximates l q v (axis l q v s (k*r)) s k := by
  intro z
  let h := axis l q v s (k*r)
  let d := fun i => mv l q v i / s
  have step := Rat.mul_pos hp pr
  have p := coordinate_sum_bound (l:=l) (x:=diff h d) (a:=k*r)
    (fun i _ => snap_error step (mv l q v i/s)) z
  have a := sq_order (mag_nn _) p
  rw [mag_eq,dot_diff] at a
  have eq : dot l z d=form l q z v/s := by
    have dx : d=scale s⁻¹ (mv l q v) := by
      funext i;unfold d scale;rw [Rat.div_def,Rat.mul_comm]
    rw [dx,dot_scale,form,Rat.div_def,Rat.mul_comm]
  rw [eq] at a
  have u := Rat.mul_le_mul_of_nonneg_left (big z) (psquare k)
  apply Rat.le_trans a
  exact Rat.le_trans (by grind :
    norm l z * (k*r)*(norm l z*(k*r)) ≤ k*k*(r*norm l z*(r*norm l z))) u

def rootBand (v s : Rat) := 0 < s ∧ v ≤ s*s ∧ s*s ≤ 4*v

theorem scaled_component {v s d : Rat} (h : rootBand v s)
    (negative : d ≤ 0) (energy : d*d ≤ v) : 0 ≤ -d/s ∧ -d/s ≤ 1 := by
  have p := h.1
  have u : -d ≤ s := by
    apply root_order (Rat.le_of_lt p)
    have k := h.2.1
    grind
  constructor <;> apply Rat.le_of_mul_le_mul_right _ p <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] <;> grind

theorem divide_off {s Q A B : Rat} (n : 0 < s) (p : 0 ≤ B)
    (u : Q ≤ s*s) (h : A*A ≤ B*Q) :
    A/s*(A/s) ≤ B := by
  have m := Rat.mul_le_mul_of_nonneg_left u p
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos n n)
  rw [show A/s*(A/s)*(s*s)=(A/s*s)*(A/s*s) by grind,
    Rat.div_mul_cancel (Rat.ne_of_gt n)]
  grind

theorem inner_large {k u s Q : Rat} (b : 0 < Q) (bracket : rootBand Q s)
    (kp : 0 ≤ k) (h : k ≤ 1/8)
    (close : (u-Q/s)*(u-Q/s) ≤ k*k*Q) :
    Q ≤ 16*(u*u) := by
  have p := bracket.1
  have c := bracket.2.2
  have unit := Rat.div_mul_cancel (a:=Q) (Rat.ne_of_gt p)
  have q := (Rat.mul_lt_mul_right p).mp (show 0*s < Q/s*s by rw [unit];grind)
  have d := Rat.mul_le_mul_of_nonneg_right c (psquare (Q/s))
  rw [show s*s*(Q/s*(Q/s))=(Q/s*s)*(Q/s*s) by grind,unit] at d
  have enough : Q ≤ 4*(Q/s*(Q/s)) := Rat.le_of_mul_le_mul_left (by grind) b
  have small := Rat.mul_le_mul_of_nonneg_right (sq_order kp h) (Rat.le_of_lt b)
  have qa : Q/s/2 ≤ u := by
    have low : Q/s-u ≤ Q/s/2 := by
      apply root_order (by grind)
      grind
    grind
  have e := sq_order (show 0 ≤ Q/s/2 by grind) qa
  grind

end OnlineRTSP.Polytope
