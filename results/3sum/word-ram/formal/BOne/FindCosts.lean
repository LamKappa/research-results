import BOne.FindBody
import BOne.FindLast

/- Adapted from Word3/ResolveCosts.lean in W1 for the B1 integer design. -/

/-! The outer carry count is at most one scale unit. Work is reused
across the carries. All records survive until the final merge. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

theorem words_fast {X : Type} {C : Context X} (h : NatFast C C.n) :
    NatFast C (fun x => words (C.n x)) :=
  ((NatFast.const C 2).mul (h.add (NatFast.const _ 1))).add
    ((NatFast.const C 2).mul (pitch_fast h))

theorem stop_fast {X : Type} {C : Context X} {W : X → ℕ}
    (h : NatFast C C.n) (hw : NatFast C W) :
    NatFast C (fun x => stop (W x) (C.n x)) :=
  (hw.add (words_fast h)).change (fun _ => (stop_eq ..).symm)

theorem words_bits (n : ℕ) : words n ≤ 32 * charge n n 1 := by
  have h₀ := bits_two n
  have h₁ := Nat.mul_le_mul_left n h₀
  unfold words pitch Source.depth charge
  rw [Nat.pow_one,Nat.succ_mul n,Nat.mul_left_comm n (2+2)]
  omega

private theorem nextPow {z a b i j : ℕ} (ha : a ≤ z^i) (hb : b ≤ z) (he : i+1=j) :
    a*b ≤ z^j := by
  rw [←he,pow_succ];exact Nat.mul_le_mul ha hb

private theorem mono {z i j : ℕ} (hz : 0 < z) (he : i ≤ j) : z^i ≤ z^j :=
  Nat.pow_le_pow_right hz he

private theorem lengths {z c a i j : ℕ} (h : c ≤ z^i) (t : a ≤ z) (hz : 0 < z) (he : i+1=j) :
    4*c*a + 4*c + 6 ≤ 14*z^j ∧ 4*c*(a+1) + 4*c ≤ 12*z^j := by
  have ha : c*a ≤ z^j := nextPow h t he
  have hc : c ≤ z^j := h.trans (mono hz (by omega : i ≤ j))
  have h₀ := Nat.one_le_pow j z hz
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 4 c a]
  omega

private theorem all {z a b i j k : ℕ} (h : a ≤ z) (g : b ≤ 12*z^i) (hz : 0 < z)
    (e : i ≤ k) (inc : j+1=k) :
    a*(20*z^j+1)+b ≤ 33*z^k := by
  have h₀ := Nat.one_le_pow j z hz
  have h₁ : a*(20*z^j+1) ≤ z*(21*z^j) :=
    Nat.mul_le_mul h (by omega)
  rw [Nat.mul_left_comm,←pow_succ',inc] at h₁
  have h₂ : z^i ≤ z^k := mono hz e
  omega

variable (u : BOne.Setup.Data T w)

theorem mask_bound : carries κ u.n ≤ u.z :=
  u.carries

theorem words_bound : words u.n ≤ (64*BOne.Dims.factor 1)*u.z^(Dims.reserve+1) := by
  have ht := u.fitted.charge (t:=u.n) (i:=BOne.Dims.reserve) (A:=1)
    (by rw [one_mul];exact u.fitted.enough) 1
  apply (words_bits u.n).trans
  apply (Nat.mul_le_mul_left 32 ht).trans_eq
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  rfl

theorem need_bound (R : ℕ) : need u R ≤ R+14*u.z^(Dims.reserve+1) := by
  have h := (lengths (u.ok.lengthC.trans u.fitted.enough) (mask_bound u) u.positive
    (by decide : BOne.Dims.reserve+1=(Dims.reserve+1))).1
  unfold need finalSize past
  rw [Nat.add_assoc R,Nat.add_assoc R]
  exact Nat.add_le_add_left h _

theorem final_bound : finalTicks u ≤ 12*u.z^(Dims.reserve+1) :=
  (lengths (u.ok.lengthC.trans u.fitted.enough) (mask_bound u) u.positive
    (by decide : BOne.Dims.reserve+1=(Dims.reserve+1))).2

theorem final_charge (j : ℕ) :
    charge u.n (finalTicks u) j ≤ (13*BOne.Dims.factor j)*u.z^(Dims.reserve+1+1) := by
  have h := u.fitted.charge (i:=(Dims.reserve+1)) (A:=12) (final_bound u) j
  exact h

def allowance := 20*u.z^elapsedBits
def subtotal := carries κ u.n*(allowance u+1)+finalTicks u

theorem body_bound (v : View T w) : v.elapsed ≤ allowance v.u := v.elapsed_bound

theorem subtotal_bound : subtotal u ≤ 33*u.z^(elapsedBits+1) :=
  all (mask_bound u) (final_bound u) u.positive
    (by decide : (Dims.reserve+1) ≤ (elapsedBits+1)) (by decide : elapsedBits+1=(elapsedBits+1))

theorem subtotal_charge (j : ℕ) :
    charge u.n (subtotal u) j ≤ (34*BOne.Dims.factor j)*u.z^(elapsedBits+1+1) := by
  have h := u.fitted.charge (i:=(elapsedBits+1)) (A:=33) (subtotal_bound u) j
  exact h

theorem Layout.capped {X : Type} {C : Context X} {V : X → View T w} {W R : X → ℕ}
    (a : Layout C V W R) : Does C (fun x => allowance (V x).u) (Committed C V W R) :=
  a.body.widen fun _ => body_bound _

end BOne.Resolve
