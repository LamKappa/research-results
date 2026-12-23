import Candidate.RetentionValue
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


def delayed (b R : Rat) := min b (R/2)
def balance (K b R : Rat) := max 0 (K-b+delayed b R)

def reserve (j : Nat) (R b H : Rat) :=
  if j=7 ∨ R=0 then H else commitment j R b H 0

def payment (j : Nat) (R b K : Rat) := reserve j R (delayed b R) (balance K b R)
def slopeOf (j : Nat) (P : Rat) := if j=7 then 1 else (row j).price*P
def carryPrice (j : Nat) (P B Y : Rat) :=
  let C := delayed B Y
  if j=7 then C-B else C-Y*loss j P 0-slopeOf j P*(B-C)

def Permitted (j : Nat) (P B Y : Rat) :=
  j=7 ∨ ((j≤4 ∨ j=6) ∧ 0 ≤ P ∧ P≤1/2 ∧ P*Y=delayed B Y)

theorem permitted_rate (m : Permitted j P B Y) : 0 ≤ slopeOf j P ∧ slopeOf j P ≤ 1 := by
  rcases m with rfl|⟨k,v,t,_⟩
  · rw [slopeOf,ite_eq_left rfl];exact ⟨by decide +kernel,Rat.le_refl⟩
  · have a := Rat.mul_le_mul_of_nonneg_right (coefficient j).2 v
    rw [slopeOf,ite_eq_right (by omega)]
    exact ⟨Rat.mul_nonneg (coefficient j).1 v,by grind⟩

theorem delayed_ratios (h : Ratios R b H r W p k X w) (q : Rat) :
    (1-X)*R=R-r ∧ (p-q*X)*R=b-q*r ∧
    delayed (p-q*X) (1-X)*R=delayed (b-q*r) (R-r) := by
  have a : (1-X)*R=R-r := by have := h.fraction;grind
  have b0 : (p-q*X)*R=b-q*r := by rw [show (p-q*X)*R=p*R-q*(X*R) by grind,h.weight,h.fraction]
  refine ⟨a,b0,?_⟩
  have c := Rat.le_of_lt h.pos
  unfold delayed
  by_cases v : p-q*X ≤ (1-X)/2
  · have := Rat.mul_le_mul_of_nonneg_right v c
    rw [show min (p-q*X) ((1-X)/2)=p-q*X by grind];grind
  · have := Rat.mul_le_mul_of_nonneg_right (show (1-X)/2 ≤ p-q*X by grind) c
    rw [show min (p-q*X) ((1-X)/2)=(1-X)/2 by grind];grind

theorem reserve_paid (mode : Permitted j P B Y) (_room : 0 < R) (nonneg : 0 ≤ Y*R) (K : Rat)
    {T Q : Rat} (size : Y*R=T) (left : B*R=Q) (clock : delayed B Y*R=delayed Q T) :
    R*carryPrice j P B Y+slopeOf j P*K ≤ payment j T Q K := by
  have prices := permitted_rate mode
  by_cases last : j=7
  · simp only [last,payment,carryPrice,reserve,slopeOf,ite_true,true_or,Rat.one_mul]
    unfold balance;grind
  have eq := (mode.resolve_left last).2.2.2
  have atTime : P*T=delayed Q T := by rw [←size,←Rat.mul_assoc,eq,clock,size]
  let D := delayed Q T
  let K0 := balance K Q T
  have k0 : 0 ≤ K0 := by unfold K0 balance;grind
  have v : K-Q+D ≤ K0 := by unfold K0 balance D;grind
  have lever := Rat.mul_le_mul_of_nonneg_left v prices.1
  have fixed : R*carryPrice j P B Y+slopeOf j P*K =
      D-T*loss j P 0+slopeOf j P*(K-Q+D) := by
    dsimp only [carryPrice];rw [ite_eq_right last]
    rw [show R*(delayed B Y-Y*loss j P 0-slopeOf j P*(B-delayed B Y))=
        delayed B Y*R-(Y*R)*loss j P 0-slopeOf j P*(B*R-delayed B Y*R) by grind,
        size,left,clock]
    unfold D;grind
  rw [fixed]
  by_cases zero : T=0
  · have low := Rat.mul_le_mul_of_nonneg_right prices.2 k0
    have t0 : D=0 := by unfold D;rw [←atTime,zero,Rat.mul_zero]
    rw [payment,reserve,ite_eq_left (.inr zero)]
    change _ ≤ K0
    rw [Rat.one_mul] at low
    rw [show T*loss j P 0=0 by rw [zero,Rat.zero_mul],t0,Rat.sub_self,Rat.zero_add]
    rw [t0] at lever;exact Rat.le_trans lever low
  · have pos : 0 < T := by grind
    have nominal : D/T=P := by rw [←show P*T=D from atTime,Rat.mul_div_cancel (Rat.ne_of_gt pos)]
    have normalized : K0/T*T=K0 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
    have rebate := congrArg (fun z => (row j).price*P*z) normalized
    rw [payment,reserve,ite_eq_right (show ¬(j=7 ∨ T=0) by grind)]
    change _ ≤ T*guarantee j (D/T) (K0/T) (0/T)
    rw [nominal,guarantee,show 0/T=0 by rw [Rat.div_def,Rat.zero_mul]]
    rw [slopeOf,ite_eq_right last] at lever ⊢
    change P*T=D at atTime
    grind

end OnlineRTSP.Listing
