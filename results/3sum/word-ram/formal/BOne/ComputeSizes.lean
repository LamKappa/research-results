import Word3.Series
import BOne.AllInputs
import BOne.Rates

/-! The repetition count uses a ceiling logarithm with a fixed integer
base. Both the numerator power and every successive division are real
instruction sequences from Word3.Ram, for uniform input streams. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 8192
noncomputable section
namespace BOne.Physical
open Word3 Word3.Ram Seven
open BOne.Size (high middle rest level fixedBase invSlack order blocks largest Parameters)
variable {κ p m a J b g : ℕ} [hp : Fact p.Prime]

structure Source (P : Parameters κ p m J b) (a g : ℕ) where
  n : ℕ
  x : Instance
  pos : 0 < a
  large : Parameters.cutoff κ p m a ≤ n
  ok : Admissible x n κ g

namespace Source
variable {P : Parameters κ p m J b}
variable (u : Source P a g)

def s := blocks p m a invSlack u.n
def d := Parameters.dimension κ u.n
def z := level p m u.s

theorem input : Size.Input u.x p m u.s invSlack u.n order (fixedBase κ) κ u.d g :=
  P.input u.pos u.large u.ok

theorem base (P : Parameters κ p m J b) (ha : 0 < a) :
    2 ≤ (largest p m a)^invSlack := by
  have h := Nat.one_lt_pow (Nat.mul_ne_zero (Nat.mul_ne_zero (by decide : unit ≠ 0)
    P.positive.ne') ha.ne') hp.out.one_lt
  exact Nat.one_lt_pow (by decide : invSlack ≠ 0) h

variable {X : Type} {C : Context X} (f : X → Source P a g) (hn : NatFast C (fun x => (f x).n))
include hn

theorem places : Width C (fun x => (f x).d) :=
  Width.log ((NatFast.const C 4).mul (hn.pow κ)) Parameters.base_pos

theorem repetitions (ha : 0 < a) : Width C (fun x => (f x).s) :=
  (Width.clog (hn.pow (invSlack+1)) (base P ha)).left a

theorem power (ha : 0 < a) : NatFast C (fun x => (f x).z) :=
  ((repetitions f hn ha).left (length p m)).capacity 2

theorem axes (ha : 0 < a) :
    Width C (fun x => high m (f x).s) ∧ Width C (fun x => middle m (f x).s) ∧
      Width C (fun x => rest m (f x).s) ∧ Width C (fun x => colorBits*m*(f x).s) ∧
      Width C (fun x => tailBits*m*(f x).s) :=
  ⟨(repetitions f hn ha).left _,(repetitions f hn ha).left _,(repetitions f hn ha).left _,
    (repetitions f hn ha).left _,(repetitions f hn ha).left _⟩

theorem carries : NatFast C (fun x => 2^(f x).d) := (places f hn).capacity 2

end Source
end BOne.Physical
