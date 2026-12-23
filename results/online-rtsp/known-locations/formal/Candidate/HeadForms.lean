import Candidate.HeadDrift
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

structure Program where
  cell : Box
  region : Nat
  byX : Bool
  deriving DecidableEq, Repr

def Program.delta (p : Program) := p.cell.delta p.byX
def Program.budget (p : Program) (k : Nat) := p.cell.rest p.byX k
def Program.charge (p : Program) := initial p.region p.cell

def squaredBase : Int := scale*scale
def s2 (z : Pack) := z.mul squaredBase
def lift1 (z : Pack) := z.prod unit
def lift2 (z : Pack) := z.prod unit.square

def Program.value (s : Program) (k : Nat) (l : Pack) :=
  let X := s.cell.right.sub (s.delta.mul (k:Int))
  (lift1 X.pack).mul coins |>.plus (s.delta.pack.prod l)
def Program.adjust (s : Program) (l : Pack) :=
  (s2 (lift1 (s.delta.pack.prod l))).minus s.charge
def Program.free (s : Program) (k : Nat) (l : Pack) :=
  ((s2 (lift2 (s.budget k).pack)).mul coins).plus (s.adjust l)
def Program.quote (s : Program) (k : Nat) (l : Pack) (j : Nat) :=
  (s2 (lift2 (compute true (s.budget k) s.cell.tail j))).plus
    (s.cell.tail.pack.prod (s.adjust l))

def s3 : Rat := F*M*M*M
def s4 : Rat := s3*M

structure Ledger (p0 : Program) (x y p X z : Rat) : Prop where
  here : Inside p0.cell x y p X
  aligned : p0.cell.aligned=true
  useX : Applies p0.byX p X
  costs : Expansion x y 3 p0.charge (s3*z)
  start : z≤priceGap p X
  valid : Region p X

variable {sched : Program} {total : Pack} {z : Rat}


theorem s3_good : 0<s3 := Rat.mul_pos mpos scale_pos
theorem s4_good : 0<s4 := Rat.mul_pos s3_good scale_pos

theorem squared_cast : (squaredBase:Rat)=M*M := by
  rw [squaredBase,Rat.intCast_mul];rfl

theorem lift_once (h : Expansion x y k f p) : Expansion x y (k+1) (lift1 f) p :=
  (h.mul (unit_ok x y)).change (Rat.mul_one _)
theorem lift_twice (h : Expansion x y k f p) : Expansion x y (k+2) (lift2 f) p :=
  (h.mul ((unit_ok x y).mul (unit_ok x y))).change (by grind)

theorem scaled_twice (h : Expansion x y k f p) : Expansion x y k (s2 f) (M*M*p) := by
  have a := h.scale squaredBase
  rw [squared_cast] at a;exact a

theorem Ledger.rest (l : Ledger sched x y p X z) (cap : k≤192) :
    Sized x y (sched.budget k) (remaining p (step p X) k) :=
  l.here.rest_size l.aligned l.useX cap

theorem Ledger.size (l : Ledger sched x y p X z)
    (h : Expansion x y 1 total (F*U)) (k : Nat) :
    Expansion x y 2 (sched.value k total) (M*F*current p X k U) := by
  have r := l.here.step_size l.aligned l.useX
  have b := l.here.part.subtract (r.multiple k)
  have t := (lift_once b.exactVal).scale coins
  apply (t.add (r.exactVal.mul h)).change
  unfold current spent F;grind

theorem Ledger.diff (l : Ledger sched x y p X z)
    (h : Expansion x y 1 total (F*U)) :
    Expansion x y 3 (sched.adjust total) (s3*(step p X*U-z)) := by
  have r := l.here.step_size l.aligned l.useX
  apply ((scaled_twice (lift_once (r.exactVal.mul h))).sub l.costs).change
  unfold s3;grind

theorem Ledger.cheap (l : Ledger sched x y p X z)
    (h : Expansion x y 1 total (F*U)) (cap : k≤192) :
    Expansion x y 3 (sched.free k total)
      (s3*(remaining p (step p X) k+step p X*U-z)) := by
  have r := ((scaled_twice (lift_twice (l.rest cap).exactVal)).scale coins)
  apply (r.add (l.diff h)).change
  unfold s3 F;grind

theorem Ledger.estimate (l : Ledger sched x y p X z)
    (h : Expansion x y 1 total (F*U)) (cap : k≤192) (j : Nat) :
    ∃ T, (1-X)*(1-X)*loss j (remaining p (step p X) k/(1-X)) 0≤T ∧
      Expansion x y 4 (sched.quote k total j) (s4*(T+(1-X)*(step p X*U-z))) := by
  have y0 := l.valid.steps.2.2.2
  have ⟨u,w,g⟩ := compute_fee true (l.rest cap) l.here.tail y0
    (Rat.div_mul_cancel (Rat.ne_of_gt y0)) j
  refine ⟨u,g,?_⟩
  apply ((scaled_twice (lift_twice w)).add (l.here.tail.exactVal.mul (l.diff h))).change
  unfold s4 s3;grind

end OnlineRTSP.HeadRule

