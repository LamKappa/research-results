import Candidate.Offline2087.BreakProgram
namespace Offline2087.Circle
open OnlineRTSP OnlineRTSP.Bit OnlineRTSP.Stack

def cellBound (k w : Nat) := (w+w+1+1)*(k+1)+1

theorem cost {l b : List Rat} {H : Rat} (h : 0 < H) (p : l.Sublist b) :
    Bit.width (cells 0 H l) ≤ cellBound b.length (Bit.width (0::H::b)) := by
  have m := Nat.le_trans (cells_bound h l) (Nat.add_le_add p.length_le (Nat.le_refl _))
  let W := Bit.width ((0:Rat)::H::b)
  have each (t) (k : t ∈ cells 0 H l) : Bit.width t ≤ W+W+1 := by
    obtain ⟨_,_,_,a,z⟩ := range h k
    have u : t.1 ∈ (0:Rat)::H::b := by
      rcases a with e|f
      · rw [e];exact .head _
      · exact .tail _ (.tail _ (p.subset f))
    have v : t.2 ∈ (0:Rat)::H::b := by
      rcases z with e|f
      · rw [e];exact .tail _ (.head _)
      · exact .tail _ (.tail _ (p.subset f))
    change Bit.width (t.1,t.2) ≤ _
    rw [width_pair]
    exact Nat.add_le_add (Nat.add_le_add (width_mem u) (width_mem v)) (Nat.le_refl _)
  exact Nat.le_trans (width_list each)
    (Nat.add_le_add (Nat.mul_le_mul_left _ m) (Nat.le_refl _))

variable {I : Type} {n : I → Nat} {s : I → Expr} {x H : I → Rat} {p : I → Cell}
    {l : I → List Rat}

theorem divideCode (t : Ready n s x) (u : Ready n s p) :
    Ready n s (fun i => divideCell (x i) (p i)) := by
  have cond := (u.fst.ratLt t).and (t.ratLt u.snd)
  have a := (u.fst.pair t).cons ((t.pair u.snd).cons (t.nil _))
  have b := u.cons (u.nil _)
  exact (cond.ite a b).same
    (fun i => by simp only [divideCell,Bool.and_eq_true,decide_eq_true_eq])

theorem compute (u : Ready n s H) (v : Ready n s l) (pos : ∀ i, 0 < H i) :
    Ready n s (fun i => cells 0 (H i) (l i)) := by
  let f := fun i l => cells 0 (H i) l
  have t := ((v.const (0:Rat)).cons (u.cons v)).bound
  have k := (((t.plus t).plus (Bounded.const _ 1)).plus (Bounded.const _ 1)).times
    (v.lengthBound.plus (Bounded.const _ 1))
  have m : Bounded (fun j : Visit l => n j.i) (fun j => Bit.width (f j.i j.prev)) := by
    apply ((k.plus (Bounded.const _ 1)).reindex Visit.i).le
    intro j
    apply cost (pos j.i)
    rw [j.eq];exact List.sublist_append_left ..
  have z := (u.const (0:Rat)).pair u
  apply Calc.use
  apply v.calc.scan f (z.cons (z.nil _)).calc m
  intro y x old _
  have step := old.flatMap (fun j => divideCell j.a) (by
    intro y p ctx
    exact (divideCode (x.use.pull Visit.i ctx) p.use).calc)
  exact step.same (fun _ => (commute_cells ..).symm)

theorem integral {f : I → Rat → Rat} (t : Ready n s l) (u : Apply n s f) :
    Ready n s (fun i => (integrate (l i)).mean (f i)) := by
  have r := compute (t.const (1:Rat)) t (fun _ => by decide)
  apply r.calc.sumOn (f:=fun i p => len p*(1/1)*f i (mid p))
  intro J y k p ctx c
  have x := c.fst.use
  have z := c.snd.use
  have m := (x.ratAdd z).ratDiv (x.const 2)
  have h := (u k (fun i => mid (p i)) ctx m.calc).use
  exact (((z.ratSub x).ratMul (x.const (1/1))).ratMul h).calc
end Offline2087.Circle
