import BOne.Stock

/-! Finite counts on the common integral grid. Each estimate includes
its own binary rounding losses. Products are cardinalities or billing
expressions, and are not asserted to be computed by the algorithm. -/
namespace BOne.Seven
set_option autoImplicit false

abbrev keepBits := 303368735
abbrev hitBits := 381314019
abbrev probeBits := 381315905
abbrev timeBits := 381317160
abbrev memBits := 342052830

variable {k a b x y c z : ℕ}

theorem mul_bound (hx : x ≤ volume a k) (hy : y ≤ volume b k) :
    x*y ≤ volume (a+b) k :=
  (Nat.mul_le_mul hx hy).trans_eq (volume_mul a b k)

theorem mul_lower (hx : volume a k ≤ x) (hy : volume b k ≤ y) :
    volume (a+b) k ≤ x*y :=
  (volume_mul a b k).symm.trans_le (Nat.mul_le_mul hx hy)

theorem add_bound (hx : x ≤ volume a k) (hy : y ≤ volume a k) (hk : 0 < k) :
    x+y ≤ volume (a+1) k := by
  have h : 2 ≤ volume 1 k := by rw [volume,one_mul];exact Nat.le_self_pow hk.ne' _
  rw [←volume_mul]
  exact (Nat.add_le_add hx hy).trans
    ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ h))

theorem cancel_bound {c : ℕ} (hn : volume b k ≤ y)
    (hx : x*y ≤ volume a k) (h : a ≤ c+b) : x ≤ volume c k := by
  apply Nat.le_of_mul_le_mul_right _ (volume_pos b k)
  rw [volume_mul]
  exact (Nat.mul_le_mul_left _ hn).trans (hx.trans (volume_mono _ h))

/-- Explicit conversion between prime-power sizes and the common
binary unit. One loss of 1/210000000 in the exponent suffices. -/
theorem digit_range {p m : ℕ} (hp : 1 < p) (_ha : 1 ≤ a) (h : a ≤ digits p) :
    volume (a-1) (length p m) ≤ p^(a*m) ∧ p^(a*m) ≤ volume a (length p m) := by
  have hb : 2^(digits p-1) ≤ p := (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp).le
  constructor
  · refine le_trans ?_ (Nat.pow_le_pow_left hb (a*m))
    rw [←pow_mul,volume,length]
    apply Nat.pow_le_pow_right (by decide)
    have h₀ : (a-1)*digits p ≤ (digits p-1)*a := by
      rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul,Nat.mul_comm a];omega
    exact (show (a-1)*(m*digits p) = (a-1)*digits p*m by ring).trans_le
      ((Nat.mul_le_mul_right m h₀).trans_eq (by ring))
  · have hb' := Nat.le_pow_clog (by decide : 1 < 2) p
    refine (Nat.pow_le_pow_left hb' (a*m)).trans_eq ?_
    rw [←pow_mul,volume,length,digits]
    congr 1
    ring

theorem repeated_range {p m s : ℕ} (hp : 1 < p) (ha : 1 ≤ a) (h : a ≤ digits p) :
    volume (a-1) (length p m*s) ≤ p^(a*m*s) ∧ p^(a*m*s) ≤ volume a (length p m*s) := by
  obtain ⟨hl,hu⟩ := digit_range (m:=m) hp ha h
  rw [←volume_pow,←volume_pow,pow_mul]
  exact ⟨Nat.pow_le_pow_left hl _,Nat.pow_le_pow_left hu _⟩

theorem bit_tax {n : ℕ} (h : 3*n ≤ k) : 8^n ≤ volume 1 k := by
  have h' : 8^n = (2:ℕ)^(3*n) := by rw [pow_mul];rfl
  rw [volume,one_mul,h']
  exact Nat.pow_le_pow_right (by decide) h

theorem retained {Y v f n : ℕ} (hv : v ≤ volume (viewBits+3) k)
    (h : 3*n ≤ k) (hf : volume (colorBits-1) k ≤ f)
    (hY : Y * f ≤ 8^n * v) : Y ≤ volume keepBits k :=
  cancel_bound hf (hY.trans (mul_bound (bit_tax h) hv)) (by decide)

theorem visits {Y u : ℕ} (hy : Y ≤ volume keepBits k) (hu : u ≤ volume siteBits k) :
    Y*u ≤ volume probeBits k := mul_bound hy hu

theorem expanded {v w u n l f g X : ℕ} (hk : 0 < k)
    (hv : v ≤ volume (viewBits+3) k)
    (hw : w ≤ volume (saveBits+2+(wordBits+1)+siteBits) k)
    (hu : u ≤ volume siteBits k) (h : 3*(l+n) ≤ k)
    (hf : volume (colorBits-1) k ≤ f) (hfu : f ≤ volume colorBits k)
    (hg : volume (tailBits-1) k ≤ g)
    (hX : X * (g * (f*f)) ≤ 8^(l+n) * (w+n*(v*u*(f*f)))) :
    X ≤ volume hitBits k := by
  have ht : n ≤ volume 1 k := by
    rw [volume,one_mul];exact le_trans (show n ≤ k by omega) (Nat.lt_two_pow_self.le)
  have hb := mul_bound ht (mul_bound (mul_bound hv hu) (mul_bound hfu hfu))
  have hw' : w ≤ volume (1+(viewBits+3+siteBits+(colorBits+colorBits))) k :=
    hw.trans (volume_mono _ (by decide))
  have ha := add_bound hw' hb hk
  exact cancel_bound (mul_lower hg (mul_lower hf hf))
    (hX.trans (mul_bound (bit_tax h) ha)) (by decide)

theorem numerical :
    probeBits ≤ timeBits ∧ hitBits ≤ timeBits ∧ keepBits ≤ memBits ∧
    unit + highBits = memBits ∧ unit + (maskBits+4) ≤ timeBits ∧
    unit + siteBits + colorBits + tailBits ≤ timeBits := by decide

end BOne.Seven
