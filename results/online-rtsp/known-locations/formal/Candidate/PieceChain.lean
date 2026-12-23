import Candidate.RectanglePass
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}
variable {sched : Program} {total : Pack} {z : Rat}


def partCheck (s : Program) (k' : Nat) (m : Pack) : List Nat → Nat → Pack → Bool
  | [],k,u => decide (k=k' ∧ u=m)
  | a::r,k,u => decide (k<192) && pass s k u a && partCheck s k' m r (k+1) (u.plus (bump a))

theorem join {tail : Pack} {l r : List Nat}
    (p : partCheck sched n tail l k total=true) (q : sweep sched j r n tail=true) :
    sweep sched j (l++r) k total=true := by
  induction l generalizing k total with
  | nil =>
    obtain ⟨rfl,rfl⟩ := (of_decide_eq_true p : k=n ∧ total=tail)
    exact q
  | cons a l ih =>
    rw [partCheck,Bool.and_eq_true] at p
    rw [List.cons_append,sweep,Bool.and_eq_true]
    exact ⟨p.1,ih p.2⟩

theorem tile_ok {a b : Option Trial} (v : belongs i t=true) (d : (a.isSome||b.isSome)=true)
    (one : checkSide i t false a=true) (two : checkSide i t true b=true) :
    (Sheet.stop a b).valid i t=true := by
  rw [Sheet.valid,v,d,one,two];rfl

theorem halves_ok {a b : Sheet} {l r : Box} {axis : Bool}
    (one : a.valid i l=true) (two : b.valid i r=true)
    (p : t.lower axis=l ∧ t.upper axis=r) : (Sheet.split axis a b).valid i t=true := by
  rw [Sheet.valid,p.1,p.2,one,two];rfl

theorem root_ok {a : Sheet} (h : a.valid i t=true)
    (p : origin i j=t) : a.valid i (origin i j)=true := by
  rw [p];exact h

end OnlineRTSP.HeadRule

