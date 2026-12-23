import Candidate.ImmediatePrice
namespace OnlineRTSP.Enclose
open Listing Deterministic

def tenK (n : Nat) := const (fixed (n:Int) 10000)
def bid (c : Code) := tenK c.steps
def alpha (c : Code) := tenK c.chain
def tilt (c : Code) := const (fixed (c.theta:Int) 100)
def Tile.Y (t : Tile) := one.sub t.X
def directQ (c : Code) (s : Jet) := if c.tag=7 then (bid c).mul s else bid c

def request (c : Code) (t : Tile) :=
  if c.tag=6 then (bid c).add ((t.P.sub (bid c)).div t.X) else directQ c t.P

def spend (c : Code) (t : Tile) :=
  if c.tag=6 then t.P.sub ((bid c).mul t.Y) else t.X.mul (request c t)

def remain (c : Code) (t : Tile) :=
  if c.tag=6 then (bid c).mul t.Y else
  if c.tag=7 then t.P.mul (one.sub ((bid c).mul t.X)) else t.P.sub (spend c t)

def portionCheck (c : Code) (t : Tile) :=
  (if c.tag=6 then t.X.positive && decide (c.steps≤5000) else true) &&
  decide (0 ≤ (request c t).val.lo ∧ (request c t).val.hi ≤ quantum ∧ 0 ≤ (remain c t).val.lo)

structure Portion (c : Code) (t : Tile) (p X : Rat) : Prop where
  Q : Marks t p X (request c t) (c.q p X)
  pay : Marks t p X (spend c t) (c.q p X*X)
  idle : Marks t p X (remain c t) (p-c.q p X*X)
  ok : 0 ≤ c.q p X ∧ c.q p X ≤ 1 ∧ c.q p X*X ≤ p
  rule : c.tag=6 → c.steps≤5000

variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem tenMark (t : Tile) (p X : Rat) (n : Nat) :
    Marks t p X (tenK n) ((n:Rat)/10000) := by
  have j := fixed_exact (d0:=10000) (by decide +kernel) (n:Int) (by decide +kernel)
  rw [Rat.intCast_natCast,Rat.intCast_ofNat] at j
  exact ⟨_,const_ok j ..⟩

theorem proposal (t : Tile) (p X : Rat) (c : Code) : Marks t p X (bid c) c.t := tenMark .. 
theorem installment (t : Tile) (p X : Rat) (c : Code) : Marks t p X (alpha c) c.a := tenMark .. 
theorem direction (t : Tile) (p X : Rat) (c : Code) : Marks t p X (tilt c) c.omega := by
  have j := fixed_exact (d0:=100) (by decide +kernel) (c.theta:Int) (by decide +kernel)
  rw [Rat.intCast_natCast,Rat.intCast_ofNat] at j
  exact ⟨_,const_ok j ..⟩

theorem Within.markY (k : Within t p X) : Marks t p X t.Y (1-X) :=
  (m1 ..).sub k.markX

theorem portion (k : Within t p X) (ok : portionCheck c t=true) : Portion c t p X := by
  simp only [portionCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨test,lo,hi,base⟩ := ok
  have check (e : c.tag=6) : t.X.positive=true ∧ c.steps≤5000 := by
    simpa only [ite_eq_left e,Bool.and_eq_true,decide_eq_true_eq] using test
  have P := k.markP;have L := k.markX;have b := proposal t p X c
  have Q : Marks t p X (request c t) (c.q p X) := by
    unfold request directQ Code.q
    split
    · rename_i e;exact b.add ((P.sub b).div L (check e).1)
    · split
      · exact b.mul P
      · exact b
  have A : Marks t p X (spend c t) (c.q p X*X) := by
    rw [spend];split
    · rename_i e
      apply (P.sub (b.mul k.markY)).move
      rw [Code.q,ite_eq_left e,Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt (L.pos (check e).1))]
      grind
    · exact (L.mul Q).move (Rat.mul_comm ..)
  have B : Marks t p X (remain c t) (p-c.q p X*X) := by
    rw [remain];split
    · rename_i e
      apply (b.mul k.markY).move
      rw [Code.q,ite_eq_left e,Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt (L.pos (check e).1))]
      grind
    · rename_i e;split
      · rename_i f
        apply (P.mul ((m1 ..).sub (b.mul L))).move
        rw [Code.q,ite_eq_right e,ite_eq_left f];grind
      · exact P.sub A
  have u := (mz t p X).order B base
  exact ⟨Q,A,B,⟨(mz t p X).order Q lo,Q.order (m1 ..) hi,by grind⟩,fun e => (check e).2⟩

end OnlineRTSP.Enclose
