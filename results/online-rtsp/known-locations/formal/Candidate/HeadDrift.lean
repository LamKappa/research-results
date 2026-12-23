import Candidate.HeadMarket
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

def current (p X : Rat) (k : Nat) (U : Rat) :=
  X-spent p X k+step p X*U

def safe (p X : Rat) (k : Nat) (U G : Rat) :=
  surplus p X k G≤step p X*U

def next (p X : Rat) (G w : Rat) := G+increase (step p X) (X-G) w

theorem cross_increment {r E : Rat} (d0 : 0≤d) (_v0 : 0≤v) (e0 : 0≤E) (room : d≤r)
    (bound : 2*w≤v*(r+E)) :
    d-increase d r w ≤ E+d*v := by
  by_cases d1 : d=0
  · rw [d1];unfold increase;grind
  have pos : 0<r := by grind
  by_cases cap : 1≤v
  · have := Rat.mul_le_mul_of_nonneg_left cap d0
    unfold increase;grind
  have max1 := Rat.mul_le_mul_of_nonneg_left bound d0
  have n := Rat.mul_nonneg d0 e0
  have u := Rat.mul_le_mul_of_nonneg_left (show v≤1 by grind) n
  have h := Rat.mul_le_mul_of_nonneg_right room e0
  have x := Rat.div_mul_cancel (a:=2*d*w) (Rat.ne_of_gt pos)
  have ok : 2*d*w/r≤E+d*v := by apply Rat.le_of_mul_le_mul_right _ pos;rw [x];grind
  unfold increase;grind

theorem Rejected.continue_with (a : Rejected p X k G w) (go : k<192)
    (live : safe p X k U G) (rate : 0≤v) (cost : 2*w≤v*current p X k U) :
    safe p X (k+1) (U+v) (next p X G w) := by
  have E : 0≤step p X*U-surplus p X k G := by unfold safe at live;grind
  have j : current p X k U=X-G+(step p X*U-surplus p X k G) := by unfold current surplus;grind
  rw [j] at cost
  have u := cross_increment a.small.steps.1 rate E (a.early go).1 cost
  unfold safe next surplus;rw [spent_next];unfold surplus at *;grind

theorem continue_full (live : safe p X k U G) (w : Rat) :
    safe p X (k+1) (U+1) (next p X G w) := by
  have z : 0≤increase (step p X) (X-G) w := by unfold increase;grind
  unfold safe next surplus at *;rw [spent_next];grind

theorem Rejected.linear (a : Rejected p X k G w) (live : safe p X k U G)
    (lower : Z≤priceGap p X)
    (first : 2*(remaining p (step p X) k+step p X*U-Z)≤v*current p X k U)
    (second : 2*(remaining p (step p X) k+step p X*U-Z)+
      (2*remaining p (step p X) k-(1-X))≤v*current p X k U) :
    2*w≤v*current p X k U := by
  have := a.single;unfold idle at this;unfold safe at live;grind

def PriceTest (i : Nat) (p X : Rat) (k : Nat) (Z T : Rat) :=
  baseIndex i ∧ 2*remaining p (step p X) k≤1-X ∧
  (1-X)*(1-X)*loss i (remaining p (step p X) k/(1-X)) 0 ≤ T ∧ Z≤priceGap p X

theorem Rejected.slope (a : Rejected p X k G w) (live : safe p X k U G)
    (h : PriceTest i p X k Z T) :
    (row i).price*remaining p (step p X) k*w < T+(1-X)*(step p X*U-Z) := by
  have ⟨rate,ok,c,j⟩ := h
  have u := a.ordinary rate ok
  have v := Rat.mul_le_mul_of_nonneg_left (show surplus p X k G-priceGap p X≤step p X*U-Z
    by unfold safe at live;grind) (Rat.le_of_lt a.small.steps.2.2.2)
  dsimp only at u;grind

theorem Rejected.lower_positive (a : Rejected p X k G w) (i : Nat) :
    0≤(row i).price*remaining p (step p X) k*w := by
  have k0 := (a.small.elapsed a.limit).2.1
  have b0 : 0≤remaining p (step p X) k := by unfold remaining;unfold spent at k0;grind
  exact Rat.mul_nonneg (Rat.mul_nonneg (coefficient i).1 b0) a.fee

theorem Rejected.continue_paid (a : Rejected p X k G w) (go : k<192)
    (live : safe p X k U G) (h : PriceTest i p X k Z T) (rate : 0≤v)
    (bound : 2*(T+(1-X)*(step p X*U-Z))≤
      (row i).price*remaining p (step p X) k*v*current p X k U) :
    safe p X (k+1) (U+v) (next p X G w) := by
  have q := a.slope live h
  have u := a.lower_positive i
  by_cases z : step p X=0
  · unfold safe next surplus at *
    rw [spent_next,z];unfold increase;rw [Rat.div_def];rw [z] at live
    grind
  have hi : 0<remaining p (step p X) k := by have := (a.early go).2;have := a.small.steps.1;grind
  apply a.continue_with go live rate
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos (axis_positive h.1) hi)
  grind

end OnlineRTSP.HeadRule

