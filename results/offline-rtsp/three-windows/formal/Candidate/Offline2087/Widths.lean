import Candidate.Offline2087.Plain
import Candidate.Offline2087.CommonSources
import Candidate.Offline2087.PriorityMachine

/-! Relating the self-delimiting tree encodings of the three auxiliary
programs to ordinary binary digits. One bit is counted per record or list
constructor, one for a Boolean or a sign, and ordinary binary digits for
each label, level, absolute numerator and positive denominator. -/
namespace Offline2087.Auxiliary
open OnlineRTSP OnlineRTSP.Bit OnlineRTSP.Stack

class Fields (A : Type) [Codec A] where
  bits : A → Nat
  sizes : ∀ a : A, Bit.width a ≤ 16*bits a ∧ bits a≤3*Bit.width a
export Fields (bits)

instance : Fields Nat where
  bits := digits
  sizes x := by
    have := width_nat x
    have u : 0<digits x := by unfold digits;omega
    omega
instance (n : Nat) : Fields (Fin n) where
  bits i := digits i.val
  sizes i := Fields.sizes i.val
instance : Fields Bool where
  bits _ := 1
  sizes x := by cases x <;> decide +kernel
instance : Fields Rat where
  bits := ratBits
  sizes x := by
    have := rwidth x
    have := width_bits x
    have := width_pos x
    omega

variable {A B : Type} [Codec A] [Codec B] [Fields A] [Fields B]
instance : Fields (A×B) where
  bits u := bits u.1+bits u.2+1
  sizes := by
    rintro ⟨a,b⟩
    have := Fields.sizes a
    have := Fields.sizes b
    rw [width_pair]
    dsimp only
    omega

def listSize : List A → Nat
  | [] => 1
  | a::l => bits a+listSize l+1

instance : Fields (List A) where
  bits := listSize
  sizes l := by
    induction l with
    | nil => rw [listSize,width_nil];decide
    | cons a l ih =>
      have := Fields.sizes a
      rw [listSize,width_cons]
      omega

variable {I : Type} {X Y : I → Type} [∀ i, Codec (X i)] [∀ i, Codec (Y i)]
    [∀ i, Fields (X i)] {a : ∀ i, X i} {b : ∀ i, Y i}

def DigitsTime (a : ∀ i, X i) (b : ∀ i, Y i) : Prop :=
  ∃ (m : Machine) (p : Poly), ∀ i, ∃ t,
    m.Sends (pack (bytes a i)) t (pack (bytes b i)) ∧
    (pack (bytes b i)).length ≤ t ∧ t ≤ p.atN (bits (a i))

theorem digit_time (u : Implements (bytes a) (bytes b)) : DigitsTime a b := by
  obtain ⟨m,p,r⟩ := u
  refine ⟨m,p.substP (16*Poly.var),fun i => ?_⟩
  obtain ⟨t,h,k⟩ := r i
  refine ⟨t,h,h.writes,?_⟩
  rw [Poly.subst_eval]
  exact Nat.le_trans k (p.mono (Fields.sizes (a i)).1)

theorem binary_auxiliaries :
    DigitsTime Priority.Task.packIn Priority.Task.packOut ∧
    DigitsTime Instance.packIn Instance.packOut ∧
    DigitsTime Many.packIn Many.packOut ∧
    DigitsTime Plain.packIn Plain.packOut := by
  refine ⟨digit_time (certified Priority.Task.code),digit_time Instance.machine,
    digit_time (certified Many.code),digit_time ?_⟩
  obtain ⟨m,p,h⟩ := Plain.D1
  refine ⟨m,p,fun i => ?_⟩
  obtain ⟨t,s,k,_⟩ := h i
  exact ⟨t,s,k⟩
end Offline2087.Auxiliary
