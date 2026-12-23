import Candidate.HeadForms
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}
variable {sched : Program} {total : Pack} {z : Rat}


def approved (s : Program) (k j : Nat) :=
  decide (j≤4 ∨ j=6) && ((s.budget k).mul 2).le s.cell.tail

def exitTest (s : Program) (k : Nat) (acc : Pack) (j : Nat) :=
  if j=7 then good (s.free k acc).rev
  else approved s k j && good (s.quote k acc j).rev

def rateDiff (s : Program) (k : Nat) (acc : Pack) (j : Nat) (v : Pack) :=
  let Z := (s.value k acc).prod v
  let top := (s2 (Z.prod (s.budget k).pack)).mul (raw j).A
  top.minus ((s.quote k acc j).mul (200*coins))

def simpleDiff (s : Program) (k : Nat) (acc v : Pack) :=
  (s2 ((s.value k acc).prod v)).minus ((s.free k acc).mul (2*coins))

def extraWait (s : Program) (k : Nat) :=
  (s2 (lift2 (((s.budget k).mul 2).sub s.cell.tail).pack)).mul (coins*coins)

def rateTest (s : Program) (k : Nat) (acc : Pack) (j : Nat) (v : Pack) :=
  if j=7 then
    let y := simpleDiff s k acc v
    good (lift1 y) && good (lift1 (y.minus (extraWait s k)))
  else approved s k j && good (rateDiff s k acc j v)

theorem approved_rate (u : Ledger sched x y p X z) (ok : approved sched k j=true)
    (cap : k≤192) :
    baseIndex j ∧ 2*remaining p (step p X) k≤1-X := by
  have ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨show j≤4 ∨ j=6 from of_decide_eq_true a,simple_half (u.rest cap) u.here.tail b⟩

theorem time_price (v0 : Rejected p X k G w) (h : safe p X k U G)
    (l : z≤priceGap p X) : 0<remaining p (step p X) k+step p X*U-z := by
  have m := v0.need;unfold goal at m
  unfold safe surplus spent at h;unfold priceGap at l;unfold remaining;grind

theorem no_last (h : Ledger sched x y p X z) (live : Rejected p X k G w)
    (u : safe p X k U G) (record : Expansion x y 1 total (F*U))
    (done : exitTest sched k total j=true) : False := by
  rw [exitTest] at done;split at done
  · have b := (h.cheap record live.limit).neg.positive h.here.unit (by decide) done
    have := Rat.mul_pos s3_good (time_price live u h.start);grind
  · obtain ⟨g,c⟩ := Bool.and_eq_true_iff.mp done
    have ⟨id,cap⟩ := approved_rate h g live.limit
    have ⟨t,lo,f⟩ := h.estimate record live.limit j
    have a := f.neg.positive h.here.unit (by decide) c
    have denial := live.slope u (show PriceTest j p X k z t from ⟨id,cap,lo,h.start⟩)
    have j0 := live.lower_positive j
    have := Rat.mul_pos s4_good (show 0<t+(1-X)*(step p X*U-z) by grind);grind

theorem fee_normalized (h : Ledger sched x y p X z) (cap : k≤192)
    (record : Expansion x y 1 total (F*U)) (value : Expansion x y 1 f (F*v))
    (u : Expansion x y 4 (sched.quote k total j) (s4*T)) :
    Expansion x y 4 (rateDiff sched k total j f)
      (100*F*s4*((row j).price*remaining p (step p X) k*v*current p X k U - 2*T)) := by
  have pay := scaled_twice (((h.size record k).mul value).mul (h.rest cap).exactVal)
  apply ((pay.scale (raw j).A).sub (u.scale (200*coins))).change
  rw [price_eq,Rat.intCast_mul,Rat.intCast_ofNat]
  unfold s4 s3 F;grind

theorem simple_normalized (h : Ledger sched x y p X z) (cap : k≤192)
    (record : Expansion x y 1 total (F*U)) (value : Expansion x y 1 f (F*v)) :
    Expansion x y 3 (simpleDiff sched k total f)
      (F*s3*(v*current p X k U-2*(remaining p (step p X) k+step p X*U-z))) := by
  have pay := scaled_twice ((h.size record k).mul value)
  apply (pay.sub ((h.cheap record cap).scale (2*coins))).change
  rw [Rat.intCast_mul,Rat.intCast_ofNat]
  unfold s3 F;grind

theorem wait_normalized (h : Ledger sched x y p X z) (cap : k≤192) :
    Expansion x y 3 (extraWait sched k)
      (F*s3*(2*remaining p (step p X) k-(1-X))) := by
  have pay := ((h.rest cap).scaleBy (show (0:Int)≤2 by decide)).subtract h.here.tail
  apply ((scaled_twice (lift_twice pay.exactVal)).scale (coins*coins)).change
  rw [Rat.intCast_mul,Rat.intCast_ofNat]
  unfold s3 F;grind

end OnlineRTSP.HeadRule

