import StaticCore.SolveBits
import StaticCore.RestoreJoin
namespace OnlineRTSP.Bit
open Stack Polytope

def midTest (f : Nat → Bool) (pair : Nat × Nat) :=
  let mid := (pair.1+pair.2)/2
  if pair.2 ≤ pair.1 then pair else
    if f mid then (pair.1,mid) else (mid+1,pair.2)

theorem mid_eq (f : Nat → Bool) (x y t : Nat) :
    (repeatN (midTest f) (x,y) t).2 = halve f t x y := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    rw [repeat_succ,halve,midTest]
    simp only
    by_cases ord : y ≤ x
    · rw [ite_eq_left ord,ite_eq_left ord,ih]
      cases t <;> simp [halve,ord]
    · rw [ite_eq_right ord,ite_eq_right ord]
      split <;> exact ih .. 

theorem lo_hi (f : Nat → Bool) (a t : Nat) :
    let p := repeatN (midTest f) (0,a) t
    p.1 ≤ a ∧ p.2 ≤ a := by
  induction t with
  | zero => simp [repeatN]
  | succ t ih =>
    dsimp only at ih
    rw [repeatN]
    generalize repeatN (midTest f) (0,a) t=v at ih ⊢
    unfold midTest
    dsimp only
    split
    · exact ih
    · split <;> constructor <;> dsimp only <;> omega

variable {I : Type} {n : I → Nat} {s : I → Expr} {k : I → Nat}
theorem Ready.binaryMin {f : I → Nat → Bool} (a : Ready n s k) (t : Apply n s f) :
    Ready n s (fun i => Polytope.binaryMin (f i) (k i)) := by
  have size := ((Bounded.const n 8).times a.digits).plus (Bounded.const _ 3)
  have eq : Ready n s (fun i => Bit.repeatN (midTest (f i)) (0,k i) (OnlineRTSP.digits (k i))) := by
    apply Calc.use
    apply a.digitCount.loop ((a.const 0).pair a).calc size
    · intro i m _
      have r := lo_hi (f i) (k i) m
      exact pair_cap r.1 r.2
    · intro J z p u _ ctx old
      have v := old.use
      have mid := (v.fst.add v.snd).half
      have yes := ((t.pull p ctx).atArg mid.calc).use
      have moved := yes.ite (v.fst.pair mid) ((mid.add (mid.const 1)).pair v.snd)
      exact ((v.snd.le v.fst).ite v moved).calc.same (fun i => by simp [midTest])
  exact eq.snd.same (fun _ => mid_eq ..)

end OnlineRTSP.Bit
