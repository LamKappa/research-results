import BOne.Frequency
import Word3.Denom

/-! Fixed integer scales before tensor powering. The two input factors
use the same scale, and the decoding factor has its own scale. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Word3.Transform Finset

variable {C W : Type} [AddCommGroup C] [DecidableEq C] [Fintype W]

structure Integral (K : Kernel C W (·+·)) where
  fromData : W → C → ℤ
  toData : C → W → ℤ
  u : ℕ
  v : ℕ
  hu : 0 < u
  hv : 0 < v
  hin : ∀ i j, (fromData i j:ℚ) = u*K.input i j
  hout : ∀ i j, (toData i j:ℚ) = v*K.out i j

theorem integral_exists [Fintype C] (K : Kernel C W (·+·)) : Nonempty (Integral K) := by
  obtain ⟨u,hu,a,ha⟩ := Word3.Denom.clear2 K.input
  obtain ⟨v,hv,b,hb⟩ := Word3.Denom.clear2 K.out
  exact ⟨⟨a,b,u,v,hu,hv,ha,hb⟩⟩

namespace Integral
variable {K : Kernel C W (·+·)} (R : Integral K) {s : ℕ}
def enc (w : Fin s → W) (x : Fin s → C) := ∏ i, R.fromData (w i) (x i)
def dec (x : Fin s → C) (w : Fin s → W) := ∏ i, R.toData (x i) (w i)
def scale (s : ℕ) := (R.u^s * R.u^s) * R.v^s

theorem scale_pos (s : ℕ) : 0 < R.scale s :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos R.hu) (Nat.pow_pos R.hu)) (Nat.pow_pos R.hv)

theorem enc_eq (w : Fin s → W) (x : Fin s → C) :
    (R.enc w x:ℚ) = (R.u:ℚ)^s * (K.power (Fin s)).input w x := by
  simp only [enc,Int.cast_prod,R.hin,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Kernel.power]

theorem dec_eq (x : Fin s → C) (w : Fin s → W) :
    (R.dec x w:ℚ) = (R.v:ℚ)^s * (K.power (Fin s)).out x w := by
  simp only [dec,Int.cast_prod,R.hout,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Kernel.power]

variable {H E U : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  (D : Cells H E U (Fin s → C)) (T : Shifts H E U (Fin s → C))

def left (w : Fin s → W) (x : Ax H E U) :=
  if x.2 = D.a T x.1 then D.A x.1 * R.enc w (D.left T x.1) else 0

def right (w : Fin s → W) (x : Ax H E U) :=
  if x.2 = D.b T x.1 then D.B x.1 * R.enc w (D.right T x.1) else 0

theorem left_eq (w : Fin s → W) (x : Ax H E U) :
    (R.left D T w x:ℚ) = (R.u:ℚ)^s * D.xform T (K.power (Fin s)) w x := by
  unfold left Cells.xform
  split
  · rw [Int.cast_mul,enc_eq];ring
  · simp

theorem right_eq (w : Fin s → W) (x : Ax H E U) :
    (R.right D T w x:ℚ) = (R.u:ℚ)^s * D.yform T (K.power (Fin s)) w x := by
  unfold right Cells.yform
  split
  · rw [Int.cast_mul,enc_eq];ring
  · simp

end Integral
end BOne
