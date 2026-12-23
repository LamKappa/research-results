import StaticCore.Initial
namespace OnlineRTSP.Polytope

theorem pow_plus (a : Rat) (m n : Nat) : a^(m+n)=a^m*a^n := by
  induction n with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem pow_times (a : Rat) (m n : Nat) : a^(m*n)=(a^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero,Rat.pow_zero,Rat.pow_zero]
  | succ n ih => rw [Nat.mul_succ,pow_plus,ih,Rat.pow_succ]

theorem power_prod (a b : Rat) (m : Nat) : (a*b)^m=a^m*b^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ];grind

theorem power_one (n : Nat) : (1:Rat)^n=1 := by
  induction n with
  | zero => exact Rat.pow_zero _
  | succ n ih => rw [Rat.pow_succ,ih,Rat.mul_one]

theorem power_le {a b : Rat} (lo : 0 ≤ a) (hi : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ,Rat.pow_succ];exact px (Rat.pow_nonneg lo) ih lo hi

theorem power_lt {a b : Rat} (lo : 0 ≤ a) (hi : a < b) {n : Nat} (p : 0 < n) :
    a^n < b^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  have left := Rat.mul_le_mul_of_nonneg_right (power_le lo (Rat.le_of_lt hi) m) lo
  have right := Rat.mul_lt_mul_of_pos_left hi (Rat.pow_pos (n:=m) (show 0 < b by grind))
  rw [Rat.pow_succ,Rat.pow_succ];grind

def block (n : Nat) := 131072*(n+1)
def epochs (n : Nat) (B r : Rat) := orderOf (1+radiusSq n B/(r*r))+1
def attempts (n : Nat) (B r : Rat) := (block n * epochs n B r)*n

theorem short_decay {d : Rat} (p : 0 ≤ d) (_q : d ≤ 1) (n : Nat) :
    d^n*(1+(n:Rat)*(1-d)) ≤ 1 := by
  induction n with
  | zero => rw [Rat.pow_zero];grind
  | succ n ih =>
    have t := Rat.mul_nonneg (show 0 ≤ (n:Rat)+1 by have := Rat.natCast_nonneg (a:=n);grind)
      (psquare (1-d))
    have le : d*(1+((n+1:Nat):Rat)*(1-d)) ≤ 1+(n:Rat)*(1-d) := by
      rw [Rat.natCast_add];grind
    rw [Rat.pow_succ,Rat.mul_assoc]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg p)) ih

theorem half_block (n : Nat) : (decay n)^(block n)*2 ≤ 1 := by
  have ⟨p,u⟩ := decay_range n
  have e : (block n:Rat)*(1-decay n)=1 := by
    have x : 0 < 2048*((n:Rat)+1) := by have := Rat.natCast_nonneg (a:=n);grind
    have t : pace n*(2048*((n:Rat)+1))=1 := Rat.div_mul_cancel (Rat.ne_of_gt x)
    simp only [block,decay,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  have b := short_decay (Rat.le_of_lt p) (Rat.le_of_lt u) (block n)
  rwa [e,show (1:Rat)+1=2 by grind] at b

theorem initial_nn (n : Nat) (B : Rat) : 0 ≤ radiusSq n B :=
  Rat.mul_nonneg Rat.natCast_nonneg (psquare _)

theorem upper_start (n : Nat) (B : Rat) {r : Rat} (pr : 0 < r) :
    radiusSq n B < (2:Rat)^epochs n B r*(r*r) := by
  have p := Rat.mul_pos pr pr
  have q := nonnegative_ratio (initial_nn n B) p
  have u := (log_measures (show 1 ≤ 1+radiusSq n B/(r*r) by grind)).2
  change _ < ((2^epochs n B r:Nat):Rat) at u
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at u
  have k := Rat.mul_lt_mul_of_pos_right u p
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt p)] at k
  grind

theorem epoch_bound (n : Nat) (B : Rat) {r : Rat} (pr : 0 < r) :
    (decay n)^(block n*epochs n B r)*radiusSq n B < r*r := by
  have p := (decay_range n).1
  let e := epochs n B r
  have w := Rat.pow_pos (n:=block n) p
  have t := power_le (Rat.mul_nonneg (Rat.le_of_lt w) (by grind)) (half_block n) e
  rw [power_prod,power_one] at t
  have a := Rat.mul_lt_mul_of_pos_left (upper_start n B pr)
    (Rat.pow_pos (n:=e) w)
  have b := Rat.mul_le_mul_of_nonneg_right t (psquare r)
  rw [pow_times]
  unfold e at *;grind

theorem iteration_cap {n : Nat} (pn : 0 < n) (B : Rat) {r : Rat} (pr : 0 < r) :
    (decay n)^(attempts n B r)*(radiusSq n B)^n < (r*r)^n := by
  rw [attempts,pow_times (decay n) (block n*epochs n B r),←power_prod]
  exact power_lt (Rat.mul_nonneg (Rat.le_of_lt (Rat.pow_pos (decay_range n).1)) (initial_nn n B))
    (epoch_bound n B pr) pn

end OnlineRTSP.Polytope
