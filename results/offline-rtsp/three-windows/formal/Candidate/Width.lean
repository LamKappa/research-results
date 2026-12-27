import Candidate.Reduction

/-! Binary payload sizes. We use maximum component width for algebra, then
    charge the full signed numerator and denominator in the encoded input. -/
namespace OnlineRTSP

def width (q : Rat) : Nat := max (digits q.num.natAbs) (digits q.den)

theorem digits_pos (n : Nat) : 0 < digits n := by unfold digits;omega

theorem fits (n : Nat) : n < 2^digits n := by
  by_cases h : n=0
  · subst n; exact Nat.pow_pos (by decide)
  · exact (Nat.log2_lt h).mp (by unfold digits;omega)

theorem digits_bound {n k : Nat} (h : n < 2^k) (hk : 0 < k) : digits n ≤ k := by
  by_cases e : n=0
  · subst n;change 1 ≤ k;exact hk
  · exact (Nat.log2_lt e).mpr h

theorem digits_mono {m n : Nat} (h : m ≤ n) : digits m ≤ digits n :=
  digits_bound (Nat.lt_of_le_of_lt h (fits _)) (digits_pos n)

theorem digits_pair (m n : Nat) : digits (m+n) ≤ max (digits m) (digits n) + 1 := by
  let k := max (digits m) (digits n)
  have a : m < 2^k := Nat.lt_of_lt_of_le (fits m) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  have b : n < 2^k := Nat.lt_of_lt_of_le (fits n) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  apply digits_bound (k:=k+1) _ (by omega)
  rw [Nat.pow_succ];omega

theorem digits_prod (m n : Nat) : digits (m*n) ≤ digits m + digits n := by
  apply digits_bound _ (by have := digits_pos m;omega)
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (fits _) (fits _)

theorem width_bits (q : Rat) : width q ≤ ratBits q ∧ ratBits q ≤ 2*width q + 1 := by
  unfold width ratBits mag;omega

theorem width_pos (q : Rat) : 0 < width q :=
  Nat.lt_of_lt_of_le (digits_pos q.den) (Nat.le_max_right ..)

theorem width_quot (a b : Int) : width (Rat.divInt a b) ≤ max (digits a.natAbs) (digits b.natAbs) := by
  by_cases z : b=0
  · subst b
    rw [Rat.divInt_zero]
    change 1 ≤ max _ _
    exact Nat.le_trans (digits_pos a.natAbs) (Nat.le_max_left ..)
  have aux : ∀ v : Rat, Rat.divInt a b = v → width v ≤ max (digits a.natAbs) (digits b.natAbs) := by
    rintro ⟨u,d,p,q⟩ eq
    obtain ⟨k,nk,ea,eb⟩ := Rat.divInt_num_den z eq
    rw [ea,eb,Int.natAbs_mul,Int.natAbs_mul]
    have h := Int.natAbs_pos.mpr nk
    change max (digits u.natAbs) (digits d) ≤ max (digits (u.natAbs*k.natAbs)) (digits (d*k.natAbs))
    have a := digits_mono (Nat.le_mul_of_pos_right u.natAbs h)
    have b := digits_mono (Nat.le_mul_of_pos_right d h)
    omega
  exact aux _ rfl

theorem width_add (x y : Rat) : width (x+y) ≤ width x + width y + 1 := by
  have a : (x.den : Int) ≠ 0 := by have := x.den_nz;omega
  have b : (y.den : Int) ≠ 0 := by have := y.den_nz;omega
  have eq := Rat.divInt_add_divInt x.num y.num a b
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at eq
  rw [eq]
  apply Nat.le_trans (width_quot _ _)
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_trans (digits_mono (Int.natAbs_add_le ..))
    rw [Int.natAbs_mul,Int.natAbs_mul]
    change digits (x.num.natAbs*y.den + y.num.natAbs*x.den) ≤ _
    have l := digits_pair (x.num.natAbs*y.den) (y.num.natAbs*x.den)
    have p := digits_prod x.num.natAbs y.den
    have q := digits_prod y.num.natAbs x.den
    unfold width;omega
  · rw [Int.natAbs_mul]
    change digits (x.den*y.den) ≤ _
    have := digits_prod x.den y.den
    unfold width;omega

theorem width_mul (x y : Rat) : width (x*y) ≤ width x + width y := by
  have eq := Rat.divInt_mul_divInt x.num y.num (d₁:=(x.den:Int)) (d₂:=(y.den:Int))
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at eq
  rw [eq]
  apply Nat.le_trans (width_quot _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul]
  change max (digits (x.num.natAbs*y.num.natAbs)) (digits (x.den*y.den)) ≤ _
  have := digits_prod x.num.natAbs y.num.natAbs
  have := digits_prod x.den y.den
  unfold width;omega

@[simp] theorem width_neg (x : Rat) : width (-x) = width x := by
  simp [width]

theorem width_sub (x y : Rat) : width (x-y) ≤ width x + width y + 1 := by
  rw [Rat.sub_eq_add_neg]
  exact Nat.le_trans (width_add ..) (by rw [width_neg];omega)

theorem width_div (x y : Rat) : width (x/y) ≤ width x + width y := by
  rw [Rat.div_def]
  apply Nat.le_trans (width_mul ..)
  apply Nat.add_le_add_left
  rw [Rat.inv_def]
  apply Nat.le_trans (width_quot ..)
  change max (digits y.den) (digits y.num.natAbs) ≤ width y
  unfold width;omega

theorem width_max (a b : Rat) : width (max a b) ≤ max (width a) (width b) := by
  rw [Rat.max_def];split <;> omega

theorem width_min (a b : Rat) : width (min a b) ≤ max (width a) (width b) := by
  rw [Rat.min_def];split <;> omega

@[simp] theorem width_zero : width 0 = 1 := by decide +kernel
@[simp] theorem width_one : width 1 = 1 := by decide +kernel
@[simp] theorem width_two : width 2 = 2 := by decide +kernel

theorem width_alarm (t : Rat) : width (alarm t) ≤ width t + 4 := by
  have eq : alarm t = 2*t+1 := by unfold alarm;grind
  rw [eq]
  have p := width_add (2*t) 1
  have q := width_mul 2 t
  rw [width_one] at p
  rw [width_two] at q
  omega

end OnlineRTSP
