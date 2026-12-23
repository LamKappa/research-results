import Candidate.FeeTest
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}
variable {sched : Program} {total : Pack} {z : Rat}


theorem release_nonneg {e : Rat} (pos : 0<e) (h : 0≤e*a) : 0≤a := by
  apply Rat.le_of_mul_le_mul_left _ pos;rw [Rat.mul_zero];exact h

theorem check_step (h : Ledger sched x y p X z) (cap : k<192)
    (record : Expansion x y 1 total (F*U)) (value : Expansion x y 1 f (F*v)) (v0 : 0≤v)
    (test : rateTest sched k total j f=true) (a : Rejected p X k G w) (prev : safe p X k U G) :
    safe p X (k+1) (U+v) (next p X G w) := by
  have c := Nat.le_of_lt cap
  have unit := h.here.unit
  rw [rateTest] at test
  split at test
  · obtain ⟨n,m⟩ := Bool.and_eq_true_iff.mp test
    have b := simple_normalized h c record value
    have baseOrder := (lift_once b).positive unit (by decide) n
    have u := lift_once (b.sub (wait_normalized h c))
    have e := u.positive unit (by decide) m
    have pos := Rat.mul_pos coins_pos s3_good
    have q := release_nonneg pos baseOrder
    have s : 0≤F*s3*((v*current p X k U-2*(remaining p (step p X) k+step p X*U-z))-
      (2*remaining p (step p X) k-(1-X))) := by grind
    have b0 := release_nonneg pos s
    exact a.continue_with cap prev v0 (a.linear prev h.start (by grind) (by grind))
  · obtain ⟨d,t⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨j0,lim⟩ := approved_rate h d c
    obtain ⟨T,u,q⟩ := h.estimate record c j
    have n := (fee_normalized h c record value q).positive unit (by decide) t
    have pos := Rat.mul_pos (Rat.mul_pos (show (0:Rat)<100 by decide +kernel) coins_pos) s4_good
    have b := release_nonneg pos n
    exact a.continue_paid cap prev (show PriceTest j p X k z T from ⟨j0,lim,u,h.start⟩) v0 (by grind)

def slice (w i : Nat) := ((w >>> (4+46*i))%70368744177664 : Nat)
def model (w : Nat) : Four := ⟨slice w 0,slice w 1,slice w 2,slice w 3⟩
def regionRate (w : Nat) (x y : Rat) := (model w).eval x y/F

theorem rate_nn (h : UnitBox x y) (w : Nat) : 0≤regionRate w x y := by
  have a := h.mix (model w) 0
    ⟨by dsimp only [model];rw [Rat.intCast_natCast];exact Rat.natCast_nonneg,
      by dsimp only [model];rw [Rat.intCast_natCast];exact Rat.natCast_nonneg,
      by dsimp only [model];rw [Rat.intCast_natCast];exact Rat.natCast_nonneg,
      by dsimp only [model];rw [Rat.intCast_natCast];exact Rat.natCast_nonneg⟩
  apply Rat.le_of_mul_le_mul_right _ coins_pos
  rw [Rat.zero_mul,regionRate,Rat.div_mul_cancel (Rat.ne_of_gt coins_pos)]
  exact a

theorem rate_formula (w : Nat) (x y : Rat) :
    Expansion x y 1 (model w).store (F*regionRate w x y) := by
  rw [regionRate,Rat.mul_comm F,Rat.div_mul_cancel (Rat.ne_of_gt coins_pos)]
  exact shape ..

def bump (w : Nat) := if w%16=8 then unit.mul coins else (model w).store
def pass (s : Program) (k : Nat) (total : Pack) (w : Nat) :=
  decide (w%16=8) || rateTest s k total (w%16) (model w).store

theorem next_step {entry : Nat} (h : Ledger sched x y p X z) (cap : k<192)
    (record : Expansion x y 1 total (F*U))
    (test : pass sched k total entry=true)
    (a : Rejected p X k G w) (prev : safe p X k U G) :
    ∃ u, Expansion x y 1 (total.plus (bump entry)) (F*u) ∧
      safe p X (k+1) u (next p X G w) := by
  unfold bump
  split
  · have one : Expansion x y 1 (unit.mul coins) (F*1) := (unit_ok x y).scale coins
    exact ⟨U+1,(record.add one).change (by rw [Rat.mul_add]),continue_full prev _⟩
  · rename_i e
    have t := (Bool.or_eq_true_iff.mp test).resolve_left (fun h => e (of_decide_eq_true h))
    have r := rate_formula entry x y
    exact ⟨_,(record.add r).change (show _=F*(U+regionRate entry x y) by rw [Rat.mul_add]),
      check_step h cap record r (rate_nn h.here.unit entry) t a prev⟩

end OnlineRTSP.HeadRule

