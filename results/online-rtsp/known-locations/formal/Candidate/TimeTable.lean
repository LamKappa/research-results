import Candidate.VerifiedDrift
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}
variable {sched : Program} {total : Pack} {z : Rat}


inductive Failure (p X : Rat) : Nat → Rat → Prop
| last {G w : Rat} (bad : Rejected p X 192 G w) : Failure p X 192 G
| more {k : Nat} {G w : Rat} (a : Rejected p X k G w) (room : k<192)
   (rem : Failure p X (k+1) (next p X G w)) : Failure p X k G

def sweep (s : Program) (j : Nat) : List Nat → Nat → Pack → Bool
  | [],k,l => exitTest s k l j
  | a::r,k,l => decide (k<192) && pass s k l a && sweep s j r (k+1) (l.plus (bump a))

structure Trial where
  last : Nat
  steps : List Nat
  deriving Repr

def examine (sched : Program) (z : Trial) :=
  sweep sched z.last z.steps 0 (val 0)

theorem impossible (h : Ledger sched x y p X z) {l : List Nat}
    (valid : sweep sched j l k total=true) (trace : Expansion x y 1 total (F*U))
    (prev : safe p X k U G) (fail : Failure p X k G) : False := by
  induction l generalizing k G U total with
  | nil =>
    rw [sweep] at valid
    cases fail with
    | last a => exact no_last h a prev trace valid
    | more a _ _ => exact no_last h a prev trace valid
  | cons a l ih =>
    simp only [sweep,Bool.and_eq_true,decide_eq_true_eq] at valid
    cases fail with
    | last _ => omega
    | more bad room rem =>
      obtain ⟨_,w,j⟩ := next_step h room trace valid.1.2 bad prev
      exact ih valid.2 w j rem

def belongs (i : Nat) (t : Box) :=
  decide (i<5 ∧ sideX i≤t.l ∧ t.h≤sideX (i+1)) && t.aligned

theorem enters (w : Inside t x y p X) (valid : belongs i t=true) (r : Region p X)
    (ok : Applies tag p X) : ∃ z, Ledger ⟨t,i,tag⟩ x y p X z := by
  obtain ⟨u,j⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨a,b,c⟩ := of_decide_eq_true u
  have l : WithinRate i X :=
    ⟨a,Rat.le_trans (Rat.intCast_le_intCast.mpr b) w.part.left,
      Rat.le_trans w.part.right (Rat.intCast_le_intCast.mpr c)⟩
  obtain ⟨z,g,h⟩ := initial_bound l w
  exact ⟨z,w,j,ok,h,g,r⟩

theorem excluded (m : Covers t p X) (e : belongs i t=true) (r : Region p X)
    (ok : Applies tag p X) {l : Trial} (test : examine ⟨t,i,tag⟩ l=true) :
    ¬Failure p X 0 0 := by
  obtain ⟨x,y,w⟩ := m.localize
  obtain ⟨z,h⟩ := enters w e r ok
  apply impossible (k:=0) (G:=0) (U:=0) h test
  · rw [Rat.mul_zero];exact expansion_zero ..
  · unfold safe surplus spent;rw [show ((0:Nat):Rat)=0 by decide +kernel];grind

end OnlineRTSP.HeadRule

