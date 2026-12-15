import Evidence.PrimeWord
import Evidence.PrimeImports

/-!
Inversion for the short field constants of the transform. The computation
acts on ordinary low-bit-first tapes. It never calls a field inverse,
nonconstructive generator, factorization or unit test. The exponent
2p−3 is positive also for p=2, so the same loop returns zero on zero.
Field operations below occur in the specification and its proof.
-/
namespace MinPlus.PrimeInverse
open RealT4
open PrimeWord (Tape)
open Wire (value)

variable {w p : ℕ}

def product (w : ℕ) (m x y : Tape) : Run Tape :=
  let a := PrimeWord.execute .mul x y
  let b := PrimeWord.execute .mod a.val m
  let c := PrimeWord.copy w b.val
  ⟨c.val,a.cost+b.cost+c.cost+16⟩

theorem product_eq {m : Tape} (hm : value m = p) (hp : 1 < p) (hw : p < 2^w) (x y : Tape) :
    value (product w m x y).val = value x * value y % p := by
  simp only [product,PrimeWord.copy_eq,PrimeWord.correct,Machine.Arith.act,hm]
  exact Wire.recover ((Nat.mod_lt _ (show 0 < p by omega)).trans hw)

theorem product_len (w : ℕ) (m x y : Tape) :
    (product w m x y).val.length = w := by
  simp only [product,PrimeWord.copy_eq,Wire.write_length]

theorem product_cost {m x y : Tape} (hm : m.length ≤ w) (hx : x.length ≤ w) (hy : y.length ≤ w) :
    (product w m x y).cost ≤ 2600*(w+1)^2 := by
  have hl : (PrimeWord.execute .mul x y).val.length ≤ 3*w+1 :=
    PrimeWord.core_len .mul hx hy
  have a := PrimeWord.cost .mul hx hy
  have b := PrimeWord.cost .mod hl (show m.length ≤ 3*w+1 by omega)
  simp only [product,PrimeWord.copy_cost]
  nlinarith only [a,b,Nat.zero_le w,Nat.zero_le (w^2)]

/-- The recursive call has consumed the more significant exponent
digits. The two products include their reductions and output copies. -/
def ladder (w : ℕ) (m x : Tape) : Tape → Run Tape
  | [] => ⟨[true],16⟩
  | b::e =>
    let u := ladder w m x e
    let v := product w m u.val u.val
    let r := product w m v.val (if b then x else [true])
    ⟨r.val,u.cost+v.cost+r.cost+32⟩

theorem ladder_eq {m : Tape} (hm : value m = p) (hp : 1 < p) (hw : p < 2^w)
    (x e : Tape) :
    (value (ladder w m x e).val : ZMod p) = (value x : ZMod p)^(value e) := by
  induction e with
  | nil => simp [ladder,value]
  | cons b e ih =>
    simp only [ladder,product_eq hm hp hw,ZMod.natCast_mod,Nat.cast_mul,ih,← pow_add]
    cases b <;> simp [value,two_mul,pow_succ]

theorem ladder_len (hw : 1 ≤ w) (m x e : Tape) :
    (ladder w m x e).val.length ≤ w := by
  cases e with
  | nil => exact hw
  | cons _ _ => exact (product_len _ _ _ _).le

theorem ladder_cost {m x : Tape} (hw : 1 ≤ w) (hm : m.length ≤ w) (hx : x.length ≤ w)
    (e : Tape) :
    (ladder w m x e).cost ≤ 16 + e.length * (5300*(w+1)^2) := by
  induction e with
  | nil => simp [ladder]
  | cons b e ih =>
    let u := (ladder w m x e).val
    have hu := ladder_len hw m x e
    have hv := product_cost hm hu hu
    have ht : (if b then x else [true]).length ≤ w := by
      cases b <;> simp [hw,hx]
    have hr := product_cost hm (product_len w m u u).le ht
    simp only [ladder,List.length_cons]
    rw [Nat.succ_mul e.length]
    unfold u at hr
    have : 1 ≤ (w+1)^2 := Nat.pow_pos (by omega)
    omega

/-- The first port consumes 2p and 3, not a precomputed exponent.
The final allowance covers reading the width, the two input tapes,
dispatch, and delivering the answer. -/
def digits (w : ℕ) (m x : Tape) : Run Tape :=
  let e := PrimeWord.port (w+1) .sub (false::m) [true,true]
  let y := ladder w m x e.val
  ⟨y.val,e.cost+y.cost+128*(w+1)⟩

theorem digits_eq {m : Tape} (hm : value m = p) (hp : 1 < p) (hw : p < 2^w) (x : Tape) :
    (value (digits w m x).val : ZMod p) = (value x : ZMod p)^(2*p-3) := by
  have he : 2*p-3 < 2^(w+1) := by rw [pow_succ]; omega
  simp only [digits,ladder_eq hm hp hw,PrimeWord.port_eq,Machine.Arith.act,
    value,Bool.toNat_false,Nat.add_zero,hm]
  change (value x : ZMod p) ^ value (Wire.write (w+1) (2*p-3)) = _
  rw [Wire.recover he]

theorem digits_cost {m x : Tape} (hw : 1 ≤ w) (hm : m.length ≤ w) (hx : x.length ≤ w) :
    (digits w m x).cost ≤ 8192*(w+1)^3 := by
  let e := PrimeWord.port (w+1) .sub (false::m) [true,true]
  have he : e.val.length = w+1 := by
    simp only [e,PrimeWord.port_eq,Wire.write_length]
  have hc : e.cost ≤ 264*(w+1+1)^2 :=
    PrimeWord.port_cost .sub (by simp [hm]) (by simp; omega)
  have hl := ladder_cost hw hm hx e.val
  rw [he] at hl
  change e.cost + (ladder w m x e.val).cost + 128*(w+1) ≤ _
  nlinarith only [hc,hl,Nat.zero_le w,Nat.zero_le (w^2),Nat.zero_le (w^3)]

theorem digits_reduced {m : Tape} (hm : value m = p) (hp : 1 < p) (hw : p < 2^w)
    (x : Tape) :
    (digits w m x).val.length = w ∧ value (digits w m x).val < p := by
  let e := PrimeWord.port (w+1) .sub (false::m) [true,true]
  have he : e.val.length = w+1 := by
    simp only [e,PrimeWord.port_eq,Wire.write_length]
  change (ladder w m x e.val).val.length = w ∧ value (ladder w m x e.val).val < p
  cases h : e.val with
  | nil => rw [h,List.length_nil] at he; omega
  | cons b es =>
    simp only [ladder,product_len,product_eq hm hp hw,true_and]
    exact Nat.mod_lt _ (by omega)

/-- Uniform bit implementation. The two input tapes encode p and its
canonical residue. The final cast only interprets the reduced output tape. -/
def reciprocal (a : ZMod p) : Run (ZMod p) :=
  let w := bits p
  let r := digits w (Wire.write w p) (Wire.write w a.val)
  ⟨(value r.val : ZMod p),r.cost⟩

theorem cubic (a : ZMod p) :
    (reciprocal a).cost ≤ 8192*(bits p+1)^3 :=
  digits_cost (bits_pos p) (Wire.write_length _ _).le (Wire.write_length _ _).le

theorem cost (a : ZMod p) :
    (reciprocal a).cost ≤ 512*(bits p+7)^4 := by
  apply (cubic a).trans
  generalize bits p = k
  nlinarith only [Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3),Nat.zero_le (k^4)]

/-- At most one quarter of a short coefficient budget, leaving room for
forming the operand and the other selector work. -/
theorem quarter (s : ℕ) (a : ZMod p) :
    (reciprocal a).cost ≤ 16*(s.log2+p.log2+8)^5 := by
  have he : bits p + 7 ≤ s.log2+p.log2+8 := by unfold bits; omega
  apply (cubic a).trans
  apply le_trans _ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left he 5))
  have h := Nat.pow_le_pow_right (bits_pos p) (show 3 ≤ 4 by decide)
  generalize bits p = k at *
  nlinarith only [h,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^4),Nat.zero_le (k^5)]

/-- Fits one short coefficient budget, including when the transform has
no nonempty output. -/
theorem slot (s : ℕ) (a : ZMod p) :
    (reciprocal a).cost ≤ 64*(s.log2+p.log2+8)^5 := by
  exact (quarter s a).trans (Nat.mul_le_mul_right _ (by decide))

theorem sum_cost {ι : Type} (S : Finset ι) (f : ι → ZMod p) :
    (∑ i ∈ S, (reciprocal (f i)).cost) ≤ S.card * (512*(bits p+7)^4) := by
  exact (Finset.sum_le_sum (fun i _ => cost (f i))).trans
    (le_of_eq (Finset.sum_const_nat (fun _ _ => rfl)))

theorem sum_slot {ι : Type} (s : ℕ) (S : Finset ι) (f : ι → ZMod p) :
    (∑ i ∈ S, (reciprocal (f i)).cost) ≤ S.card * (64*(s.log2+p.log2+8)^5) := by
  exact (Finset.sum_le_sum (fun i _ => slot s (f i))).trans
    (le_of_eq (Finset.sum_const_nat (fun _ _ => rfl)))

variable [Fact p.Prime]

theorem fermat (a : ZMod p) : a^(2*p-3) = a⁻¹ := by
  have hp := (Fact.out : p.Prime).one_lt
  by_cases hz : a = 0
  · rw [hz,zero_pow (by omega : 2*p-3 ≠ 0), inv_zero]
  have h : a^(p-1) = 1 := by
    have e : (Units.mk0 a hz)^(p-1) = 1 := by
      rw [← (Nat.prime_iff_card_units p).mp (Fact.out : p.Prime)]
      exact pow_card_eq_one
    simpa only [Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one] using
      congrArg Units.val e
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_succ,show 2*p-3+1 = (p-1)*2 by omega,pow_mul,h,one_pow]

theorem correct (a : ZMod p) : (reciprocal a).val = a⁻¹ := by
  have hp := (Fact.out : p.Prime).one_lt
  have he := digits_eq (Wire.recover (fits_bits p)) hp (fits_bits p) (Wire.write (bits p) a.val)
  rw [Wire.recover (a.val_lt.trans (fits_bits p)),ZMod.natCast_zmod_val,fermat] at he
  exact he

/-- The tape itself, before its interpretation as a field element,
has exactly the required width and value. -/
theorem encoded (a : ZMod p) :
    let w := bits p
    let y := digits w (Wire.write w p) (Wire.write w a.val)
    y.val.length = w ∧ value y.val = (a⁻¹).val ∧ y.cost ≤ 512*(w+7)^4 := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨hl,hm⟩ := digits_reduced (Wire.recover (fits_bits p)) hp (fits_bits p)
    (Wire.write (bits p) a.val)
  refine ⟨hl,?_,cost a⟩
  exact (ZMod.val_natCast_of_lt hm).symm.trans (congrArg ZMod.val (correct a))

end MinPlus.PrimeInverse
