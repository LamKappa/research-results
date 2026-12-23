import Candidate.HeadFactor
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

def axes : List Nat := [0,1,2,3,4,6,7]
def baseIndex (j : Nat) := j≤4 ∨ j=6
def reduction (Y b : Rat) := min (b/Y) (1/2)
def idle (Y b : Rat) := max 0 (b-Y/2)
def proposal (i : Nat) (Y b w : Rat) :=
  let z := reduction Y b
  if i=7 then w-idle Y b else
    Y*(z-loss i z 0)+(row i).price*z*(w-idle Y b)

def choose (p X : Rat) (k : Nat) (G w : Rat) :=
  axes.find? (fun j => decide (goal p X≤G+proposal j (1-X) (remaining p (step p X) k) w))

def increase (d R w : Rat) := max 0 (d-2*d*w/R)
def spent (p X : Rat) (k : Nat) := (k:Rat)*step p X
def surplus (p X : Rat) (k : Nat) (G : Rat) := spent p X k-G

structure Region (p X : Rat) : Prop where
  time : 0≤p
  floor : 1/20≤X
  cap : X≤13/20
  upper : p≤7/25

structure Rejected (p X : Rat) (k : Nat) (G w : Rat) : Prop where
  small : Region p X
  limit : k≤192
  gain : 0≤G
  debit : G≤spent p X k
  fee : 0≤w
  need : G<goal p X
  fail : choose p X k G w=none

theorem axis (i : Nat) : i∈axes ↔ baseIndex i ∨ i=7 := by
  simp [baseIndex,axes];constructor <;> intro h <;> omega

theorem axis_positive (h : baseIndex i) : 0<(row i).price := by
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6 := by unfold baseIndex at h;omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem Region.steps (r : Region p X) :
    0≤step p X ∧ 192*step p X≤p ∧ 192*step p X≤X ∧ 0<1-X := by
  have ⟨a,u,v,_⟩ := r;unfold step;grind

theorem Region.elapsed (r : Region p X) (cap : k≤192) :
    0≤spent p X k ∧ spent p X k≤p ∧ spent p X k≤X := by
  have ⟨nn,a,b,_⟩ := r.steps
  have s := Rat.natCast_le_natCast.mpr cap
  rw [Rat.natCast_ofNat] at s
  have := Rat.mul_le_mul_of_nonneg_right s nn
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg nn,by unfold spent;grind,by unfold spent;grind⟩

theorem spent_next (p X : Rat) (k : Nat) :
    spent p X (k+1)=spent p X k+step p X := by
  unfold spent;rw [Rat.natCast_add,Rat.natCast_ofNat];grind

theorem Rejected.early (a : Rejected p X k G w) (h : k<192) :
    step p X≤X-G ∧ step p X≤remaining p (step p X) k := by
  obtain ⟨_,b,c⟩ := a.small.elapsed (Nat.succ_le_of_lt h)
  rw [spent_next] at b c
  have := a.debit;unfold spent at *;unfold remaining;grind

theorem Rejected.all (a : Rejected p X k G w) (v : i∈axes) :
    G+proposal i (1-X) (remaining p (step p X) k) w<goal p X := by
  have u := List.find?_eq_none.mp a.fail i v
  have q : ¬goal p X≤G+proposal i (1-X) (remaining p (step p X) k) w := by
    intro e;exact u (decide_eq_true e)
  grind

theorem Rejected.single (a : Rejected p X k G w) :
    w < remaining p (step p X) k+surplus p X k G-priceGap p X+
      idle (1-X) (remaining p (step p X) k) := by
  have t := a.all ((axis 7).mpr (.inr rfl))
  rw [proposal,ite_eq_left rfl] at t
  unfold goal remaining at t
  unfold remaining surplus spent priceGap;grind

theorem enough_flat (h : 0<Y) (e : 2*b≤Y) :
    reduction Y b=b/Y ∧ idle Y b=0 ∧ b/Y*Y=b := by
  have q := Rat.div_mul_cancel (a:=b) (Rat.ne_of_gt h)
  have n : b/Y≤1/2 := by apply Rat.le_of_mul_le_mul_right _ h;rw [q];grind
  unfold reduction idle;grind

theorem Rejected.ordinary (a : Rejected p X k G w) (rate : baseIndex i)
    (limit : 2*remaining p (step p X) k ≤ 1-X) :
    let b := remaining p (step p X) k
    let Y := 1-X
    (row i).price*b*w < Y*Y*loss i (b/Y) 0+Y*(surplus p X k G-priceGap p X) := by
  let b := remaining p (step p X) k
  let Y := 1-X
  have pos := a.small.steps.2.2.2
  obtain ⟨q,v,e⟩ := enough_flat pos limit
  have t := a.all ((axis i).mpr (.inl rate))
  rw [proposal,ite_eq_right (show i≠7 by unfold baseIndex at rate;omega),q,v] at t
  have z := Rat.mul_lt_mul_of_pos_left t pos
  have k0 := congrArg (fun t => (row i).price*w*t) e
  have h0 := congrArg (fun t => Y*t) e
  have eq : spent p X k=p-b := by unfold b remaining spent;grind
  have t1 := congrArg (fun t => Y*t) eq
  change (row i).price*b*w < Y*Y*loss i (b/Y) 0+Y*(surplus p X k G-priceGap p X)
  change b/Y*Y=b at e
  unfold goal at z
  unfold surplus priceGap
  unfold b Y at *
  grind

end OnlineRTSP.HeadRule

