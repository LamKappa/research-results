import Candidate.IntegerRound
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

def flag : Nat := 2^127
def radix : Nat := 2^128
def place (n : Nat) : Nat := 1 <<< (128*n)
def repeatDigit (x n : Nat) : Nat := x*((place n-1)/(radix-1))
def grid (l : List A) (f : A→Nat) (stride : Nat := 1) :=
  l.foldr (fun a t => f a+(t <<< (128*stride))) 0
def checked (n x y : Nat) := decide (x≤y) && ((y-x) &&& repeatDigit flag n == 0)

theorem digit_pos : 0<radix := by decide +kernel
theorem flag_twice : flag+flag=radix := by decide +kernel
theorem flag_small : flag<radix := by decide +kernel

theorem place_eq (n : Nat) : place n = radix^n := by
  rw [place,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul];rfl

theorem unpack (a : A) (l : List A) (f : A→Nat) (k : Nat) :
    grid (a::l) f k=f a+radix^k*grid l f k := by
  change f a+(grid l f k <<< (128*k))=_
  rw [Nat.shiftLeft_eq,Nat.pow_mul,Nat.mul_comm (grid l f k)];rfl

theorem next (a : A) (l : List A) (f : A→Nat) :
    grid (a::l) f=f a+radix*grid l f := by rw [unpack,Nat.pow_one]

theorem repeated (l : List A) (a : Nat) :
    repeatDigit a l.length=grid l (fun _ => a) := by
  have eq : (radix-1)*grid l (fun _ => 1)+1=radix^l.length := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [next,List.length_cons,Nat.pow_succ,←ih,Nat.mul_add,Nat.mul_one]
      have k : radix-1+1=radix := by have := digit_pos;omega
      rw [←Nat.mul_assoc, Nat.add_mul,Nat.one_mul];grind
  have le : 0<radix-1 := by decide +kernel
  rw [repeatDigit,place_eq,←eq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ le]
  clear eq
  induction l with
  | nil => exact Nat.mul_zero _
  | cons t l ih => rw [next,next,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,ih]

theorem borrow (a r : Nat) (h : (r &&& (flag+radix*a))=0) :
    r%radix<flag ∧ ((r/radix) &&& a)=0 := by
  have c := congrArg (fun x : Nat => x%radix) h
  have q := congrArg (fun x : Nat => x >>> 128) h
  rw [show radix=2^128 from rfl,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show flag<2^128 from flag_small),Nat.zero_mod] at c
  rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show radix=2^128 from rfl,Nat.add_mul_div_left _ _ (show 0<2^128 from digit_pos),Nat.div_eq_of_lt (show flag<2^128 from flag_small),Nat.zero_add,
    Nat.shiftRight_eq_div_pow,Nat.zero_div] at q
  refine ⟨?_,q⟩
  by_cases e : r%radix<flag
  · exact e
  · have u := Nat.mod_lt r digit_pos
    have g : r%radix-flag<2^127 := by change _<flag;have := flag_twice;omega
    have on : (r%radix).testBit 127=true := by
      have t := Nat.testBit_two_pow_add_eq (r%radix-flag) 127
      rw [Nat.testBit_lt_two_pow g,show 2^127+(r%radix-flag)=r%radix by change flag+_= _;omega] at t
      exact t
    have b : ((r%radix) &&& flag).testBit 127=false := by
      change (r%radix &&& flag)=0 at c
      rw [c];rfl
    rw [Nat.testBit_and,on,show flag.testBit 127=true by decide +kernel] at b
    exact Bool.noConfusion b

end OnlineRTSP.Deterministic.Columns

