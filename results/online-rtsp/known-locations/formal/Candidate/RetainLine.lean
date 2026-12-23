import Candidate.RequestPortion
namespace OnlineRTSP.Enclose
open Listing Deterministic

def prior (c : Code) (t : Tile) := (spend c t).add (expense 5 (remain c t) t.X)
def unpaid (c : Code) (t : Tile) := one.sub (spend c t)
def later (c : Code) (t : Tile) :=
  let r := unpaid c t
  r.mul (expense 5 ((remain c t).div r) ((t.X.sub (spend c t)).div r))

def holdCheck (c : Code) (t : Tile) :=
  (unpaid c t).positive && (request c t).positive &&
  decide (0 < c.steps ∧ c.steps ≤ 10000 ∧ c.j=0 ∧ c.chain=0 ∧ c.sign=false ∧
    0 ≤ (t.range ((prior c t).sub (later c t))).lo)

def holdLine (i : Nat) (t : Tile) (c : Code) : Line :=
  let y := later c t
  let r := twice.minor (one.add (half.div (request c t)))
  ⟨(cost i t).sub y,(y.sub (prior c t)).mul r,(startRate i t).neg⟩

variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem min_times (u v : Rat) (nn : 0≤q) :
    min u v*q=min (u*q) (v*q) := by
  by_cases h : u ≤ v
  · have := Rat.mul_le_mul_of_nonneg_right h nn;grind
  · have := Rat.mul_le_mul_of_nonneg_right (show v≤u by grind) nn;grind

theorem ratio_rate (pos : 0 < q) (w : Rat) :
    Refill.rate q*w/q=min 2 (1+1/2/q)*w := by
  have e : min 2 (1+1/2/q)*q=Refill.rate q := by
    rw [min_times _ _ (Rat.le_of_lt pos),Rat.add_mul,Rat.one_mul,
      Rat.div_mul_cancel (Rat.ne_of_gt pos),Refill.rate]
  rw [←e,show min 2 (1+1/2/q)*q*w=min 2 (1+1/2/q)*w*q by grind,
    Rat.mul_div_cancel (Rat.ne_of_gt pos)]

theorem hold (k : Within t p X) (z : Portion c t p X)
    (tag : c.tag=4) (ok : holdCheck c t=true) :
    Certified i t p h X w c (holdLine i t c) := by
  simp only [holdCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨r,kq⟩,step,_,_,_,_,diff⟩ := ok
  have one_step : 1 ≤ (c.steps:Rat) := by
    simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (show 1 ≤ c.steps from step)
  have small : 1/10000 ≤ c.q p X := by simp [Code.q,tag,Code.t];grind
  have A : Marks t p X (prior c t) (initialLoss p X (c.q p X*X)) :=
    z.pay.add (z.idle.expense k.markX 5)
  have R : Marks t p X (unpaid c t) (1-c.q p X*X) := (m1 ..).sub z.pay
  have B : Marks t p X (later c t) (afterLoss p X (c.q p X*X)) :=
    R.mul ((z.idle.div R r).expense ((k.markX.sub z.pay).div R r) 5)
  have sign := Rat.le_trans (sign_plus diff) ((A.sub B).range k).1
  have le : afterLoss p X (c.q p X*X) ≤ initialLoss p X (c.q p X*X) := by grind
  refine ⟨by simp [Code.OK,tag,z.ok.1,z.ok.2.1,z.ok.2.2,small,le],fun lose => ?_⟩
  have J := (m2 ..).minor ((m1 ..).add ((mh ..).div z.Q kq))
  refine ⟨_,_,_,(k.cost i).sub B,(B.sub A).mul J,(k.start i).neg,?_⟩
  simp only [Code.value,tag,show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,
    show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,ite_false,ite_true,chordQuote,
    ratio_rate (z.Q.pos kq),guarantee] at lose
  grind

end OnlineRTSP.Enclose
