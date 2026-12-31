import RP.SF165.Rate.Interface

/-! A rational expression representation for reductions in the kernel. The two
numerators are nonnegative and the denominator is positive. No GCD is needed
for comparisons or any operation below. -/
namespace R65.Rate

structure Fr where
  a : ℕ
  b : ℕ
  d : ℕ
  pos : 0 < d

namespace Fr

def val (x : Fr) := ((x.a:ℚ)-x.b)/x.d
def nat (m : ℕ) : Fr := ⟨m,0,1,Nat.zero_lt_one⟩
instance (n : ℕ) : OfNat Fr n := ⟨nat n⟩
def ofRat (q : ℚ) : Fr := ⟨q.num.toNat,(-q.num).toNat,q.den,q.den_pos⟩
def neg (x : Fr) : Fr := ⟨x.b,x.a,x.d,x.pos⟩
def add (x y : Fr) : Fr :=
  ⟨x.a*y.d+y.a*x.d,x.b*y.d+y.b*x.d,x.d*y.d,Nat.mul_pos x.pos y.pos⟩
def sub (x y : Fr) : Fr :=
  ⟨x.a*y.d+y.b*x.d,x.b*y.d+y.a*x.d,x.d*y.d,Nat.mul_pos x.pos y.pos⟩
def mul (x y : Fr) : Fr :=
  ⟨x.a*y.a+x.b*y.b,x.a*y.b+x.b*y.a,x.d*y.d,Nat.mul_pos x.pos y.pos⟩
def div (x : Fr) (n : ℕ) : Fr :=
  if hn : 0 < n then ⟨x.a,x.b,x.d*n,Nat.mul_pos x.pos hn⟩ else 0
def le (x y : Fr) := x.a*y.d + y.b*x.d ≤ y.a*x.d + x.b*y.d

instance : Neg Fr := ⟨neg⟩
instance : Add Fr := ⟨add⟩
instance : Sub Fr := ⟨sub⟩
instance : Mul Fr := ⟨mul⟩
instance : HDiv Fr ℕ Fr := ⟨div⟩
instance : LE Fr := ⟨le⟩
instance (x y : Fr) : Decidable (x ≤ y) := Nat.decLe _ _
instance : Max Fr := ⟨fun x y => if x ≤ y then y else x⟩
instance : Min Fr := ⟨fun x y => if x ≤ y then x else y⟩

variable (x y : Fr)

theorem dpos (x : Fr) : 0 < (x.d:ℚ) := Nat.cast_pos.mpr x.pos
@[simp] theorem val_nat (n : ℕ) : (nat n).val = n := by simp [val,nat]
@[simp] theorem val_lit (n : ℕ) : val (OfNat.ofNat n) = (n:ℚ) := val_nat n
@[simp] theorem val_0 : (0 : Fr).val = 0 := by change (nat 0).val = _; simp
@[simp] theorem val_1 : (1 : Fr).val = 1 := by change (nat 1).val = _; simp
@[simp] theorem val_2 : (2 : Fr).val = 2 := by change (nat 2).val = _; simp
@[simp] theorem val_3 : (3 : Fr).val = 3 := by change (nat 3).val = _; simp
@[simp] theorem val_4 : (4 : Fr).val = 4 := by change (nat 4).val = _; simp
@[simp] theorem val_5 : (5 : Fr).val = 5 := by change (nat 5).val = _; simp
@[simp] theorem val_6 : (6 : Fr).val = 6 := by change (nat 6).val = _; simp
@[simp] theorem val_8 : (8 : Fr).val = 8 := by change (nat 8).val = _; simp
@[simp] theorem val_10 : (10 : Fr).val = 10 := by change (nat 10).val = _; simp
@[simp] theorem val_12 : (12 : Fr).val = 12 := by change (nat 12).val = _; simp
@[simp] theorem val_100 : (100 : Fr).val = 100 := by change (nat 100).val = _; simp
@[simp] theorem val_ofRat (q : ℚ) : val (ofRat q) = q := by
  have hv : (q.num.toNat:ℤ) - (-q.num).toNat = q.num := by omega
  have h : (q.num.toNat:ℚ) - (-q.num).toNat = q.num := by exact_mod_cast hv
  simp only [ofRat,val,h,Rat.num_div_den]
@[simp] theorem val_neg : (-x).val = -x.val := by
  change (neg x).val = _
  simp [val,neg]; ring
@[simp] theorem val_add : (x+y).val = x.val + y.val := by
  change (add x y).val = _
  simp only [val,add,Nat.cast_add,Nat.cast_mul]
  rw [div_add_div _ _ (dpos x).ne' (dpos y).ne']
  ring
@[simp] theorem val_sub : (x-y).val = x.val - y.val := by
  change (sub x y).val = _
  simp only [val,sub,Nat.cast_add,Nat.cast_mul]
  rw [div_sub_div _ _ (dpos x).ne' (dpos y).ne']
  ring
@[simp] theorem val_mul : (x*y).val = x.val*y.val := by
  change (mul x y).val = _
  simp only [val,mul,Nat.cast_add,Nat.cast_mul,div_mul_div_comm]
  ring
@[simp] theorem val_div (n : ℕ) : (x/n).val = x.val/n := by
  change (div x n).val = _
  by_cases hn : 0 < n
  · simp [div,hn,val]; ring
  simp [div,Nat.eq_zero_of_not_pos hn]
@[simp] theorem le_iff : x ≤ y ↔ x.val ≤ y.val := by
  change x.a*y.d+y.b*x.d ≤ y.a*x.d+x.b*y.d ↔
    ((x.a:ℚ)-x.b)/x.d ≤ ((y.a:ℚ)-y.b)/y.d
  rw [div_le_div_iff₀ (dpos x) (dpos y),sub_mul,sub_mul]
  have aux : x.a*y.d+y.b*x.d ≤ y.a*x.d+x.b*y.d ↔
      (x.a:ℚ)*y.d+y.b*(x.d:ℚ) ≤ (y.a:ℚ)*x.d+x.b*(y.d:ℚ) := by norm_cast
  rw [aux]
  constructor <;> intro h <;> linarith only [h]

@[simp] theorem val_max : (max x y).val = max x.val y.val := by
  change val (if x ≤ y then y else x) = _
  simp only [apply_ite val,le_iff,max_def]
@[simp] theorem val_min : (min x y).val = min x.val y.val := by
  change val (if x ≤ y then x else y) = _
  simp only [apply_ite val,le_iff,min_def]

end Fr
end R65.Rate
