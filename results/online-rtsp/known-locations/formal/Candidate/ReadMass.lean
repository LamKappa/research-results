import Candidate.Routing
import Candidate.BitRat
namespace OnlineRTSP.Bit
open Stack Deterministic
variable {I A : Type} {n : I → Nat} {s : I → Expr}
    {a b c d x : I → Rat} {m : I → Point} {μ : I → Point} {val : I → Cell}

def Values (n : I → Nat) (s : I → Expr) (m : I → Point) :=
  ∀ k, Ready n s (fun i => m i k)

theorem four_prices (p : Ready n s a) (q : Ready n s b) (r : Ready n s c) (t : Ready n s d) :
    Values n s (fun i => quad (a i) (b i) (c i) (d i)) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact p
  · exact q
  · exact r
  · exact t

theorem Values.changed (p : Values n s m) (j k : Index) :
    Values n s (fun i => changeBasis (m i) j k) := by
  intro u
  by_cases a : u=k
  · exact ((p k).ratSub (p j)).same (fun _ => by simp [put,changeBasis,a])
  · by_cases b : u=j
    · exact (((p j).const 2).ratMul (p j)).same (fun _ => by simp only [changeBasis,put,
        ite_eq_right a,ite_eq_left b])
    · exact (p u).same (fun _ => by simp [changeBasis,put,a,b])

theorem Values.initial (p : Values n s m) (j : Index) :
    Values n s (fun i => coordinates (m i) j) := by
  have q : ∀ v : Rat, Ready n s (fun _ => v) := (p 0).const
  have dv := (q (2:Rat)).ratMul (p 3)
  have cd := (q (7:Rat)).ratMul ((p 2).ratSub (p 3))
  have bc := (p 1).ratSub (p 2)
  have ab := (p 0).ratSub (p 1)
  rcases choices j with rfl|rfl|rfl|rfl
  · exact four_prices ((q 4).ratMul (dv.ratSub (p 0))) cd ((q 6).ratMul bc) ((q 5).ratMul ab)
  · exact four_prices cd ((q 6).ratMul bc) ((q 5).ratMul (dv.ratSub (p 1))) ((p 0).ratSub dv)
  · exact four_prices cd ((q 6).ratMul (dv.ratSub (p 2))) ((q 2).ratMul ((p 1).ratSub dv)) ab
  · exact four_prices ((q 7).ratMul (p 3)) ((q 3).ratMul ((p 2).ratSub dv)) ((q 2).ratMul bc) ab

theorem Ready.selectAt [Codec A] {v w : I → A} (p : Ready n s a) (q : Ready n s b)
    (y : Ready n s v) (z : Ready n s w) :
    Ready n s (fun i => if a i≤b i then v i else w i) :=
  ((p.ratLe q).ite y z).same (fun _ => by simp)

theorem Values.four [Codec A] (p : Values n s m) (z : Index → I → A)
    (all : ∀ j, Ready n s (z j)) : Ready n s (fun i => z (active (m i)) i) := by
  have dv := ((p 0).const 2).ratMul (p 3)
  have q := (p 0).selectAt dv (all 0) ((p 1).selectAt dv (all 1)
      ((p 2).selectAt dv (all 2) (all 3)))
  exact q.same (fun i => by unfold active;split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

end OnlineRTSP.Bit

