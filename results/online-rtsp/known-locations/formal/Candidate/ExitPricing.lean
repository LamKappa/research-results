import Candidate.ChainAmounts
namespace OnlineRTSP.Enclose
open Listing Deterministic Refill
variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

def shared (c : Code) (t : Tile) :=
  if c.sign then (wage c t).sub (alpha c) else zero
def deduct (c : Code) (p X : Rat) := shareBefore (c.M p X) c.a c.sign

def normalSale (i : Nat) (t : Tile) (c : Code) : Line :=
  let m := shared c t
  ⟨((cost i t).add (onward c t)).sub (t.X.mul ((flatCharge c t).add (m.mul (request c t)))),
    t.X.mul (m.sub (steepCharge c t)),m.sub (startRate i t)⟩

def fast (i : Nat) (t : Tile) (c : Code) :=
  decide (c.tag≠6 ∧ c.j≠7 ∧ c.j=i ∧ c.sign=true) && below c t
def correction (c : Code) (t : Tile) := ((coeff c.j).mul (t.P.sub (request c t))).div t.Y
def marginal (c : Code) (t : Tile) :=
  if c.chain=0 then correction c t else (correction c t).sub ((alpha c).div t.X)

def scaledSale (i : Nat) (t : Tile) (c : Code) : Line :=
  let m := shared c t
  let W := (t.P.sub (request c t)).mul (divided i t.P (tailRate c t))
  ⟨(((cost i t).sub W).sub (flatCharge c t)).sub (m.mul (request c t)),
    m.sub (steepCharge c t),marginal c t⟩

def saleTest (i : Nat) (t : Tile) (c : Code) :=
  tailCheck c t && (decide (c.chain=0) || lowerCheck c t) && chainTest c t &&
    (!fast i t c || decide (c.chain=0) || t.X.positive)

def saleLine (i : Nat) (t : Tile) (c : Code) :=
  if fast i t c then scaledSale i t c else normalSale i t c

theorem Post.shared_fee (d : Post c t p X) : Marks t p X (shared c t) (deduct c p X) := by
  unfold shared deduct shareBefore;split
  · exact d.wages.sub (installment ..)
  · exact mz ..

theorem sale_case (tag : 4 < c.tag) :
    c.value p h X w=saleQuote c.j p h X w (c.q p X) (c.tail p X) c.a c.omega c.sign := by
  rw [Code.value,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega)]

theorem ok_sale (k : Within t p X) (tag : 4 < c.tag) (z : Portion c t p X)
    (d : Post c t p X) (a : Charge c t p X) (v : c.chain=0 ∨ lowerCheck c t=true) :
    c.OK p X := by
  have le : c.a≤c.M p X := by
    rcases v with e|e
    · rw [chain_zero.mpr e];exact (permitted_rate d.mode).1
    · exact wage_floor k d e
  simp only [Code.OK,ite_eq_right (show c.tag≠0 by omega),ite_eq_right (show c.tag≠1 by omega),
    ite_eq_right (show ¬(c.tag=2∨c.tag=3) by omega),ite_eq_right (show c.tag≠4 by omega)]
  exact ⟨z.ok,d.mode,(min_positive c).1,le,(min_positive c).2,a.fit⟩

theorem normal (k : Within t p X) (tag : 4 < c.tag) (z : Portion c t p X)
    (d : Post c t p X) (a : Charge c t p X) (lose : c.value p h X w ≤ guarantee i p h X) :
    Fails t p X w h (normalSale i t c) := by
  obtain ⟨u,v,e,f,l⟩ := a.split
  have m := d.shared_fee
  refine ⟨_,_,_,((k.cost i).add (d.brought k z)).sub (k.markX.mul (e.add (m.mul z.Q))),
    k.markX.mul (m.sub f),m.sub (k.start i),?_⟩
  rw [sale_case tag,saleQuote,l,guarantee] at lose
  unfold deduct Code.M;grind

end OnlineRTSP.Enclose
