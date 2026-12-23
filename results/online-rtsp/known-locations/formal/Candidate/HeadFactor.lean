import Candidate.HomogeneousFee
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

def sideX : Nat → Int
  | 0 => 5147197440
  | 1 => 8088453120
  | 2 => 29947330560
  | 3 => 36030382080
  | 4 => 49882398720
  | _ => 66913566720

def sideP : Nat → Int
  | 0 => 0
  | 1 => 14412152832
  | 2 => 21618229248
  | 3 => 27794866176
  | _ => 28824305664

def coef : Nat → Int×Int
  | 0 => (0,0)
  | 1 => (5600,-440)
  | 2 => (6700,-760)
  | 3 => (6800,-795)
  | _ => (0,2500)

def WithinRate (i : Nat) (X : Rat) :=
  i<5 ∧ (sideX i:Rat)≤M*X ∧ M*X≤(sideX (i+1):Rat)

def creditFactor (i : Nat) (t : Box) :=
  (t.right.pack.mul (coef i).1).plus ((lit scale).pack.mul (coef i).2)

theorem in_segment (h : WithinRate i X) :
    ((coef i).1:Rat)*X+((coef i).2:Rat)=10000*discountFactor X := by
  have ⟨k,l,u⟩ := h
  have r : M=102943948800 := by decide +kernel
  rw [r] at l u
  have j : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases j with rfl|rfl|rfl|rfl|rfl <;>
    simp only [sideX,coef,discountFactor,Rat.intCast_ofNat,Rat.intCast_neg] at l u ⊢ <;>
    grind

theorem weight_at (h : WithinRate i X) (w : Inside t x y p X) :
    Expansion x y 1 (creditFactor i t) (M*10000*discountFactor X) := by
  have a := w.part.exactVal.scale (coef i).1
  have b := (single x y).exactVal.scale (coef i).2
  apply (a.add b).change
  have := congrArg (fun z => M*z) (in_segment h)
  grind

def initial (i : Nat) (t : Box) :=
  ((compute false t.left (lit scale) 0).prod (lit scale).pack).minus
    ((t.left.pack.square.prod (creditFactor i t)).mul 1000000000)

theorem initial_bound (h : WithinRate i X) (w : Inside t x y p X) :
    ∃ z, z≤priceGap p X ∧ Expansion x y 3 (initial i t) (F*M*M*M*z) := by
  obtain ⟨u,k,e⟩ := compute_fee false w.price (single x y) (by decide +kernel)
    (Rat.mul_one _) 0
  change u≤1*1*loss 0 p 0 at e
  have a := k.mul (single x y).exactVal
  have b := ((w.price.exactVal.mul w.price.exactVal).mul (weight_at h w)).scale 1000000000
  refine ⟨u-discountFactor X*sq p,?_,(a.sub b).change ?_⟩
  · unfold priceGap;grind
  · rw [money,Rat.intCast_ofNat];unfold sq;grind

end OnlineRTSP.HeadRule

