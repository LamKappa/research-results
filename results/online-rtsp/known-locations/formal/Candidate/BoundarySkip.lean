import Candidate.RightAction
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


theorem clipped_linear {G V L T : Rat}
    (x : 0 < X) (b : p ≤ 1/2) (slope : V-G ≤ 177/100*(1/2-p))
    (top : 433/1000 ≤ V) (price : 63/100 ≤ w) (credit : 13/100 ≤ h) (room : (1-X)/2 < p)
    (g : T-L=G-(1-X)*V-(1+122/100*(1/2))*((p-0*X)-(1-X)/2)+
      X*(122/100*(1/2)*(w-0)-0*w)+122/100*(1/2-p)*h) : L<T := by
  have v := Rat.mul_le_mul_of_nonneg_left credit (show 0 ≤ 1/2-p by grind)
  have a := Rat.mul_le_mul_of_nonneg_right price (Rat.le_of_lt x)
  have t := Rat.mul_le_mul_of_nonneg_right top (Rat.le_of_lt x)
  grind

theorem skip_clipped (s : Corner p X) (price : 63/100 ≤ w)
    (credit : 13/100 ≤ h) (room : (1-X)/2 < p) :
    guarantee 0 p h X < saleQuote 0 p h X w 0 (1/2) 0 0 true := by
  obtain ⟨l,b,x,_⟩ := s
  have slope := (right_change (a:=p) (by grind) b Rat.le_refl).2
  have top := right_high (a:=1/2) (by decide +kernel) Rat.le_refl
  have g := leave_zero p h X w 0 (1/2)
  rw [show Refill.rate 0=0 by decide +kernel,
    show delayed (p-0*X) (1-X)=(1-X)/2 by unfold delayed;grind] at g
  exact clipped_linear x b slope top price credit room g

def endpoint (q0 : Nat) : Code := ⟨5,q0,0,0,0,true⟩

theorem simple_prob {X B : Rat} (v : X<1) (n : 0 ≤ B) :
    let k := delayed B (1-X)/(1-X)
    0 ≤ k ∧ k ≤ 1/2 ∧ k*(1-X)=delayed B (1-X) := by
  have h : 0<1-X := by grind
  have eq := Rat.div_mul_cancel (a:=delayed B (1-X)) (Rat.ne_of_gt h)
  refine ⟨?_,?_,eq⟩
  · apply Rat.le_of_mul_le_mul_right _ h;rw [eq,Rat.zero_mul];unfold delayed;grind
  · apply Rat.le_of_mul_le_mul_right _ h;rw [eq];unfold delayed;grind

theorem end_param (s : Corner p X) {n : Nat} (q : Rat) (low : 0 ≤ q) (cap : q ≤ 1)
    (input : (endpoint n).t=q) :
    let P := (endpoint n).tail p X
    (endpoint n).OK p X ∧ P*(1-X)=delayed (p-q*X) (1-X) ∧
    (endpoint n).value p h X w=saleQuote 0 p h X w q P 0 0 true := by
  obtain ⟨l,r,x,y⟩ := s
  have : q*X ≤ p := by have := Rat.mul_le_mul_of_nonneg_right cap (Rat.le_of_lt x);grind
  have k := simple_prob (show X<1 by grind) (show 0 ≤ p-q*X by grind)
  have val : (endpoint n).q p X=q := by
    exact input
  have size : 1-X≠0 := by grind
  have eq : (endpoint n).tail p X=delayed (p-q*X) (1-X)/(1-X) := by
    rw [Code.tail,val,ite_eq_right size]
  have m : Permitted 0 ((endpoint n).tail p X) (p-q*X) (1-X) := by
    rw [eq];exact .inr ⟨by decide,k⟩
  have z := (permitted_rate m).1
  have ma : (endpoint n).a=0 := by change ((0:Nat):Rat)/10000=0;decide +kernel
  have omega : (endpoint n).omega=0 := by change ((0:Nat):Rat)/100=0;decide +kernel
  have j : (endpoint n).j=0 := rfl
  have tag : (endpoint n).tag=5 := rfl
  refine ⟨?_,by rw [eq];exact k.2.2,?_⟩
  · simp only [Code.OK,tag,val,j,ma,omega,Code.M,show ¬ (5:Nat)=0 by decide,
      show ¬ (5:Nat)=1 by decide,show ¬ (5:Nat)=2 by decide,show ¬ (5:Nat)=3 by decide,
      show ¬ (5:Nat)=4 by decide,or_self,ite_false]
    exact ⟨⟨low,cap,this⟩,m,Rat.le_refl,z,Rat.le_refl,fun t => False.elim (t rfl)⟩
  · simp only [Code.value,tag,val,j,ma,omega,show ¬ (5:Nat)=0 by decide,
      show ¬ (5:Nat)=1 by decide,show ¬ (5:Nat)=2 by decide,show ¬ (5:Nat)=3 by decide,
      show ¬ (5:Nat)=4 by decide,ite_false]
    rfl

end OnlineRTSP.Listing
