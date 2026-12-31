import BOne.FindLookup

/- Adapted from Word3/ResolveGood.lean in W1 for the B1 integer design. -/

/-! Verify a candidate by all signed digit equations for this carry.
    Both incoming bits and the final vanishing outgoing bit are read
    from the same short carry word. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

open Carry Accounting

variable {d i : X → ℕ} {q : (x : X) → Pattern (d x)} {b : ℕ}

theorem next_bit (hq : NatFast C (fun x => Columns.carryWord (q x))) (hi : Width C i) :
    NatFast C (fun x => atPos (q x) (i x+1)) :=
  (hq.fixedDigit hi.read hi.short 2 (by decide)).change
    (fun x => Columns.pattern_digit (q x) (i x))

theorem previous_bit (hq : NatFast C (fun x => Columns.carryWord (q x))) (hi : Width C i) :
    NatFast C (fun x => atPos (q x) (i x)) := by
  have h₁ := next_bit (q:=q) hq (hi.sub (NatFast.const C 1))
  apply (NatFast.ite (P:=fun x => i x = 0) (hi.read.eq (NatFast.const C 0))
    (NatFast.const C 0) h₁).change
  intro x
  by_cases h : i x = 0
  · simp [h,atPos]
  rw [ite_eq_right h,Nat.sub_add_cancel (by omega)]

theorem digit_error {a u c : X → ℕ} (hb : 0 < b)
    (ha : NatFast C a) (hu : NatFast C u) (hc : NatFast C c)
    (hq : NatFast C (fun x => Columns.carryWord (q x))) (hi : Width C i) :
    Fast C (fun x => delta b (a x) (u x) (c x) (q x) (i x)) :=
  Fast.sub (Fast.add (Fast.add (ha.fixedDigit hi.read hi.short b hb)
    (hu.fixedDigit hi.read hi.short b hb)) (previous_bit (q:=q) hq hi))
    (Fast.add (hc.fixedDigit hi.read hi.short b hb)
      (Fast.mul (Fast.const C (b:ℤ)) (next_bit (q:=q) hq hi)))

local instance exactDec {d : ℕ} (b a u z : ℕ) (q : Pattern d) :
    Decidable (Exact b a u z q) := by unfold Exact; infer_instance

theorem exact_test {a u c : X → ℕ} (hb : 0 < b)
    (ha : NatFast C a) (hu : NatFast C u) (hc : NatFast C c)
    (hq : NatFast C (fun x => Columns.carryWord (q x))) (hd : Width C d) :
    Tests C (fun x => Exact b (a x) (u x) (c x) (q x)) := by
  let N := fun x => d x+1
  let term := fun x (i : Fin (N x)) => boolNat (delta b (a x) (u x) (c x) (q x) i.val ≠ 0)
  have h := hd.add (Width.const C 1)
  have ht : ReadEach C N term := by
    intro Y E π e j hj
    have hj' : Width E (fun y => (j y).val) :=
      ⟨hj,(e.length h.short).of_le (fun _ => (j _).isLt.le)⟩
    have q' := digit_error (q:=fun y => q (π y)) hb (e.nat ha) (e.nat hu) (e.nat hc)
      (e.nat (u:=fun x => Columns.carryWord (q x)) hq) hj'
    exact Tests.not (P:=fun y => delta b (a (π y)) (u (π y)) (c (π y))
      (q (π y)) (j y).val = 0) (q'.eq (Fast.const E 0))
  have z := NatFast.sum (f:=term) h.read h.short.tiny ht
  apply Tests.change (P:=fun x => (∑ i, term x i) = 0) (z.eq (NatFast.const C 0))
  intro x
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [term,boolNat,Finset.mem_univ,true_implies,ite_eq_right_iff,one_ne_zero,
    imp_false,not_not]
  exact ⟨fun hv i hi => hv ⟨i,Nat.lt_succ_of_le hi⟩,
    fun hv i => hv i.val (Nat.le_of_lt_succ i.isLt)⟩

theorem good_by_shift {a u z : X → ℤ} {s : X → ℕ} (hb : 0 < b)
    (ha : NatFast C (fun x => shifted (s x) (a x)))
    (hu : NatFast C (fun x => shifted (s x) (u x)))
    (hz : NatFast C (fun x => shifted (2*s x) (z x)))
    (hq : NatFast C (fun x => Columns.carryWord (q x))) (hd : Width C d) :
    Tests C (fun x => good b (s x) (z x) (q x) (a x,u x)) := by
  have hf := exact_test (d:=d) (q:=q) hb ha hu hz hq hd
  exact hf.change fun _ => Iff.rfl

namespace Reads
variable (r : Reads C V)
include r

theorem good_test {a b c : X → ℤ} (ha : Fast C a) (hb : Fast C b) (hc : Fast C c)
    (h₁ : ∀ x, (a x).natAbs ≤ (V x).off)
    (h₂ : ∀ x, (b x).natAbs ≤ (V x).off)
    (h₃ : ∀ x, (c x).natAbs ≤ (V x).off) :
    Tests C (fun x => good (V x).b (V x).off (c x) (V x).q (a x,b x)) := by
  have s := r.n.pow κ
  have u := Columns.shifted_fast ha s h₁
  have v := Columns.shifted_fast hb s h₂
  have t := Columns.shifted_fast hc ((NatFast.const C 2).mul s)
    (fun x => (h₃ x).trans (Nat.le_mul_of_pos_left _ (by decide)))
  unfold View.b
  exact good_by_shift (d:=fun x => BOne.Dims.internal κ (V x).u.n) (q:=fun x => (V x).q)
    (a:=a) (u:=b) (z:=c) (s:=fun x => (V x).off) (Nat.zero_lt_of_lt (BOne.Dims.base_ge κ))
    u v t r.carry r.digits

end Reads
end BOne.Resolve
