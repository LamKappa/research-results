import StaticCore.Stored
namespace OnlineRTSP.Polytope
open Network

theorem width_nat (n : Nat) : width (n:Rat) = digits n := by
  change max (digits n) 1=digits n
  exact Nat.max_eq_left (digits_pos n)

theorem width_int (n : Int) : width (n:Rat) = digits n.natAbs := by
  change max (digits n.natAbs) 1=digits n.natAbs
  exact Nat.max_eq_left (digits_pos _)

theorem digits_pow (a n : Nat) : digits (a^n) ≤ 1+n*digits a := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.zero_mul];exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ,Nat.succ_mul]
    exact Nat.le_trans (digits_prod ..) (by omega)

theorem width_pow (x : Rat) (n : Nat) : width (x^n) ≤ 1+n*width x := by
  induction n with
  | zero => rw [Rat.pow_zero,width_one,Nat.zero_mul];omega
  | succ n ih =>
    rw [Rat.pow_succ,Nat.succ_mul]
    exact Nat.le_trans (width_mul ..) (by omega)

theorem integer_width {n : Int} {x : Rat} (h : mag (n:Rat) ≤ x) :
    width (n:Rat) ≤ width x := by
  rw [width_int]
  have e : (n.natAbs:Rat) ≤ x := by
    by_cases p : 0 ≤ n
    · have c : (n.natAbs:Int)=n := by omega
      rw [←Rat.intCast_natCast,c]
      exact Rat.le_trans (mag_self _) h
    · have c : (n.natAbs:Int)= -n := by omega
      rw [←Rat.intCast_natCast,c,Rat.intCast_neg]
      unfold mag at h;grind
  have t := Rat.natCast_le_natCast.mp (Rat.le_trans e (le_num_size x))
  exact Nat.le_trans (digits_mono t) (Nat.le_max_left ..)

theorem mul_magnitude {n : Int} {x g : Rat} (p : 0 < g) (h : mag ((n:Rat)*g) ≤ x) :
    width ((n:Rat)*g) ≤ width x+2*width g := by
  have r : mag (n:Rat) ≤ x/g := by
    rw [mag_mul,show mag g=g by unfold mag;grind] at h
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)];exact h
  have e := integer_width r
  have d := width_div x g
  have m := width_mul (n:Rat) g;omega

theorem floor_width (x : Rat) : width (x.floor:Rat) ≤ width x+2 := by
  have a := Rat.floor_le x
  have b := Rat.lt_floor_add_one x
  rw [Rat.intCast_add,Rat.intCast_one] at b
  have d : mag (x.floor:Rat) ≤ max x (-x)+1 := by unfold mag;grind
  have e := integer_width d
  have t := width_add (max x (-x)) 1
  have u := width_max x (-x)
  rw [width_one] at t;rw [width_neg] at u
  omega

theorem order_bound (x : Rat) : orderOf x ≤ width x+2 := by
  have d := floor_width x
  rw [width_int] at d
  have a := digits_mono (show x.floor.toNat ≤ x.floor.natAbs by omega)
  unfold digits orderOf at *
  omega

theorem rootScale_width (r S : Rat) :
    width (rootScale r S) ≤ width S+3*width r+6 := by
  let k := orderOf (S/(r*r))/2
  have a := width_mul r r
  have b := width_div S (r*r)
  have c := order_bound (S/(r*r))
  have e := width_mul ((2:Rat)*(2^k:Nat)) r
  have f := width_mul 2 ((2^k:Nat):Rat)
  have l : digits (2^k) ≤ k+1 := digits_bound (by rw [Nat.pow_succ];have t:=Nat.pow_pos (by decide : 0<2) (n:=k);omega) (by omega)
  rw [width_two,width_nat] at f
  unfold rootScale;unfold k at *;omega

variable {I : Type}

theorem sum_width (l : List I) {f : I → Rat} {n : Nat} (h : ∀ i ∈ l, width (f i) ≤ n) :
    width (sumOn l f) ≤ l.length*(n+1)+1 := by
  induction l with
  | nil => simp [sumOn]
  | cons i l ih =>
    change width (f i+sumOn l f) ≤ _
    have u := h i (.head _)
    have t := ih (fun j m => h _ (.tail _ m))
    rw [List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (width_add ..) (by omega)

theorem mv_width {l : List I} {A : Matrix I} {z : Vec I} {a b : Nat}
    (inside : ∀ i ∈ l, ∀ j ∈ l, width (A i j) ≤ a) (v : ∀ i ∈ l, width (z i) ≤ b)
    (i : I) (m : i ∈ l) :
    width (mv l A z i) ≤ l.length*(a+b+1)+1 :=
  sum_width _ (fun _ h => Nat.le_trans (width_mul ..) (Nat.add_le_add (inside _ m _ h) (v _ h)))

theorem quadratic_width {l : List I} {A : Matrix I} {z : Vec I} {a b : Nat}
    (inside : ∀ i ∈ l, ∀ j ∈ l, width (A i j) ≤ a) (v : ∀ i ∈ l, width (z i) ≤ b) :
    width (quad l A z) ≤ l.length*(b+(l.length*(a+b+1)+1)+1)+1 :=
  sum_width _ (fun _ m => Nat.le_trans (width_mul ..) (Nat.add_le_add (v _ m) (mv_width inside v _ m)))

end OnlineRTSP.Polytope
