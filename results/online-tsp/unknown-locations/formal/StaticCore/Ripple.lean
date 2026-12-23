import StaticCore.BitIteration

namespace OnlineRTSP.Bit
open Stack

abbrev Register := Nat × Nat × Bool × Bits

def addCarry (a b c : Bool) := (a && b) || (a && c) || (b && c)
def low (a : Nat) := decide (a%2=1)
def carryOut (neg : Bool) (a b : Nat) (c : Bool) :=
  addCarry (neg ^^ low a) (low b) c

def pulse (neg : Bool) (v : Register) : Register :=
  (v.1/2,v.2.1/2,carryOut neg v.1 v.2.1 v.2.2.1,
    (low v.1 ^^ low v.2.1 ^^ v.2.2.1) :: v.2.2.2)

def ripple (neg : Bool) (a b k : Nat) :=
  repeatN (pulse neg) (a,b,false,[]) k

theorem wire_add (a b c : Bool) :
    (a ^^ b ^^ c).toNat + 2 * (addCarry a b c).toNat = a.toNat+b.toNat+c.toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem wire_sub (a b c : Bool) :
    (a ^^ b ^^ c).toNat+b.toNat+c.toNat = a.toNat+2*(addCarry (!a) b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem low_eq (a : Nat) : (low a).toNat = a%2 := by
  unfold low;by_cases h : a%2=1
  · rw [decide_eq_true h,h];rfl
  · rw [decide_eq_false h,show a%2=0 by omega];rfl

def back (x : Bits) := unLittle x.reverse

theorem back_cons (d : Bool) (l : Bits) :
    back (d::l) = back l+2^l.length*d.toNat := by
  unfold back
  rw [List.reverse_cons,←List.length_reverse (as:=l)]
  generalize l.reverse=u
  induction u with
  | nil => cases d <;> rfl
  | cons a u ih =>
    rw [List.cons_append,unLittle,unLittle,ih,List.length_cons,Nat.pow_succ,Nat.mul_add,
      Nat.mul_comm (2^u.length) 2,Nat.mul_assoc 2 (2^u.length)]
    omega

theorem stats (neg : Bool) (a b k : Nat) :
    let u := ripple neg a b k
    u.1=a/2^k ∧ u.2.1=b/2^k ∧ u.2.2.2.length=k := by
  induction k with
  | zero => simp [ripple,repeatN]
  | succ k ih =>
    dsimp only at ih
    change ((pulse neg (ripple neg a b k)).1=_ ∧ _)
    simp only [ripple,repeatN,pulse] at ih ⊢
    simp only [List.length_cons,ih,Nat.div_div_eq_div_mul,Nat.pow_succ,and_self]

theorem pulse_add (a b : Nat) (c : Bool) :
    (low a ^^ low b ^^ c).toNat +
      2*(a/2+b/2+(carryOut false a b c).toNat)=a+b+c.toNat := by
  have h := wire_add (low a) (low b) c
  rw [low_eq,low_eq] at h
  simp only [carryOut,Bool.false_xor];omega

theorem pulse_sub (a b : Nat) (c : Bool) :
    (low a ^^ low b ^^ c).toNat+2*(a/2)+(b+c.toNat)=
    a+2*(b/2+(carryOut true a b c).toNat) := by
  have h := wire_sub (low a) (low b) c
  rw [low_eq,low_eq] at h
  simp only [carryOut,Bool.true_xor];omega

theorem ripple_add (a b k : Nat) :
    let v := ripple false a b k
    back v.2.2.2 + 2^k*(v.1+v.2.1+v.2.2.1.toNat) = a+b := by
  induction k with
  | zero => simp [ripple,repeatN,back,unLittle]
  | succ k ih =>
    let v := ripple false a b k
    have m : v.2.2.2.length=k := (stats false a b k).2.2
    rw [show ripple false a b (k+1)=pulse false v by rfl]
    simp only [pulse,back_cons,m,Nat.pow_succ]
    rw [Nat.add_assoc,Nat.mul_assoc (2^k),←Nat.mul_add,pulse_add]
    exact ih

theorem ripple_sub (a b k : Nat) :
    let v := ripple true a b k
    back v.2.2.2 + 2^k*v.1 + b = a+2^k*(v.2.1+v.2.2.1.toNat) := by
  induction k with
  | zero => simp [ripple,repeatN,back,unLittle]
  | succ k ih =>
    let v := ripple true a b k
    have m : v.2.2.2.length=k := (stats true a b k).2.2
    rw [show ripple true a b (k+1)=pulse true v by rfl]
    simp only [pulse,back_cons,m,Nat.pow_succ]
    have z := congrArg (fun t => 2^k*t) (pulse_sub v.1 v.2.1 v.2.2.1)
    change back v.2.2.2 + 2^k*v.1 + b = a+2^k*(v.2.1+v.2.2.1.toNat) at ih
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add _ v.1] at z
    rw [Nat.mul_assoc (2^k),Nat.mul_assoc (2^k) 2]
    omega

end OnlineRTSP.Bit
