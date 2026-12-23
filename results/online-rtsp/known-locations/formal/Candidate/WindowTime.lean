import Candidate.WindowBits
namespace OnlineRTSP.Bit
open Stack Polytope

def roundUp (v : Window) (a : Rat) : Rat :=
  if (v.1.ceil:Rat) ≤ v.2 then v.1.ceil else v.1.floor+1/a

def evaluate (p : Window) (k : Nat) := simplest k p.1 p.2

theorem evaluate_next (p : Window) (k : Nat) :
    roundUp p (evaluate (nextWindow p) k)=evaluate p (k+1) := by
  simp only [evaluate,roundUp,nextWindow,simplest];split <;> rfl

variable {I : Type} {n : I → Nat} {s : I → Expr} {k m : I → Nat}
    {a : I → Rat} {p : I → Window}

theorem Ready.ceil (h : Ready n s a) : Ready n s (fun i => (a i).ceil) :=
  h.ratNeg.floor.intNeg.same (fun _ => ceil_eq _)

theorem Ready.window (h : Ready n s p) : Ready n s (fun i => nextWindow (p i)) := by
  have upper := h.fst.ceil.ofInt.ratLe h.snd
  have f := h.fst.floor.ofInt
  have left := (h.const 1).ratDiv (h.snd.ratSub f)
  have right := (h.const 1).ratDiv (h.fst.ratSub f)
  exact (upper.ite h (left.pair right)).same (fun i => by simp [nextWindow])

theorem Ready.up (h : Ready n s p) (g : Ready n s a) :
    Ready n s (fun i => roundUp (p i) (a i)) := by
  have u := h.fst.ceil.ofInt
  exact ((u.ratLe h.snd).ite u (h.fst.floor.ofInt.ratAdd ((u.const 1).ratDiv g))).same
    (fun i => by simp [roundUp])

theorem Ready.windows (h : Ready n s p) (limit : Bounded n m)
    (valid : ∀ i, WindowValid (m i) (p i)) (fuel : Unary n s k) :
    Ready n s (fun i => Bit.repeatN nextWindow (p i) (k i)) := by
  have c := ((Bounded.const _ 16).times limit).plus (Bounded.const _ 15)
  exact (fuel.loop h.calc c (fun i k _ => ((valid i).iter k).bound)
    (fun _ _ _ _ prev => prev.use.window.calc)).use

theorem Ready.interval (h : Ready n s p)
    (valid : ∀ i, 1 ≤ (p i).1 ∧ (p i).1 ≤ (p i).2) (fuel : Unary n s k) :
    Ready n s (fun i => evaluate (p i) (k i)) := by
  let m := fun i => OnlineRTSP.width (p i).1+OnlineRTSP.width (p i).2
  have b := h.fst.ratBound.plus h.snd.ratBound
  have v (i) : WindowValid (m i) (p i) := ⟨(valid i).1,(valid i).2,Nat.le_add_right ..,Nat.le_add_left ..⟩
  have total := b.plus (fuel.bound.times (b.plus (Bounded.const _ 2)))
  have c := ((Bounded.const _ 8).times total).plus (Bounded.const _ 7)
  let F := fun i j => evaluate (Bit.repeatN nextWindow (p i) (k i-j)) j
  have r : Calc n s (fun i => F i (k i)) := by
    apply fuel.walk F (h.windows b v fuel).fst.calc c
    · intro i j le
      have z := ((v i).iter (k i-j)).simplest j
      exact Nat.le_trans (rwidth _).2
        (Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.le_trans z (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ le)))) (Nat.le_refl _))
    · intro J z u j active ctx now old
      have remain := ((fuel.reindex u).after ctx).sub (now.add (now.const 1))
      have win := (h.pull u ctx).windows (b.reindex u) (fun t => v (u t)) remain
      apply (win.up old.use).calc.same
      intro t
      simp only [F]
      rw [show k (u t)-j t=(k (u t)-(j t+1))+1 by have := active t;omega,Bit.repeatN,evaluate_next]
  exact r.use.same (fun i => by simp only [F,Nat.sub_self,Bit.repeatN])

theorem limits_valid (D H : Nat) : 1 ≤ lowerBound D H ∧ lowerBound D H ≤ upperBound D H := by
  have p := grid_pos D
  have e : 0 ≤ (H:Rat)/(grid D:Rat) :=
    nonnegative_ratio Rat.natCast_nonneg p
  have r : ((H:Rat)-1)/(grid D:Rat) ≤ (H:Rat)/(grid D:Rat) := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind
  unfold lowerBound upperBound;grind

theorem Ready.restore {D H t : I → Nat} (d : Ready n s D) (h : Ready n s H) (v : Ready n s t) :
    Ready n s (fun i => extractNumber (D i) (H i) (t i)) := by
  have q := d.grid.ofNat
  have left := (d.const (1:Rat)).ratAdd ((d.const 0).ratMax
    ((v.ofNat.ratSub (d.const 1)).ratDiv q))
  have right := (d.const (1:Rat)).ratAdd (v.ofNat.ratDiv q)
  have num := (((d.const 2).mul (h.add (d.const 1))).add (d.const 1)).mul d
  have fuel : Unary n s (fun i => EuclidCount (D i) (H i+1)) :=
    Unary.times (u:=fun _ => 2) (d.const [(),()]) num.digitCount
  have value := (left.pair right).interval (fun i => limits_valid (D i) (t i)) fuel
  exact value.ratSub (d.const 1)
end OnlineRTSP.Bit
