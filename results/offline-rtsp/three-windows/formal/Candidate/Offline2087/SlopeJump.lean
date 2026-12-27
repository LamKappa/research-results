import Candidate.Offline2087.SlopeTrials
namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Stack OnlineRTSP.Bit

def Saved (run : Nat → Reply) (top : Nat) (x : Range) :=
  ∃ i≤top, ∃ j≤top, x=interval run i j

theorem step_bound (x : Range) : stepSize x≤x.2.1-x.1.1 := by
  let n := x.2.1-x.1.1
  let f := moved n (marks x).1 (marks x).2
  have v := (Bit.lo_hi f n (digits n)).2
  rw [mid_eq] at v
  exact v

theorem Saved.jump_saved {run : Nat → Reply} {N : Nat} {x : Range} (ok : Saved run N x) :
    Saved run N (jump run x) := by
  rw [jump]
  split
  · exact ok
  obtain ⟨i,a,j,b,rfl⟩ := ok
  have k : stepSize (interval run i j)≤j-i := step_bound _
  have u : left (interval run i j)≤N := by
    change i+(stepSize (interval run i j)-1)≤N;omega
  have v : right (interval run i j)≤N := by
    change i+stepSize (interval run i j)≤N;omega
  unfold keep;split
  · exact ⟨i,a,_,u,rfl⟩
  · split
    · exact ⟨_,u,_,v,rfl⟩
    · exact ⟨_,v,j,b,rfl⟩

theorem saved (run : Nat → Reply) (N k : Nat) : Saved run N (advance run N k) := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _,N,Nat.le_refl _,rfl⟩
  | succ _ ih => exact ih.jump_saved

namespace Code
variable {I : Type} {n : I → Nat} {s : I → Expr} {r : I → Range} {c : I → Rat×Rat}
    {u v : I → Nat} {run : I → Nat → Reply} {t : I → Nat}

theorem blend_change (a : Ready n s c) (m : Ready n s u) :
    Apply n s (fun i => moved (u i) (c i).1 (c i).2) := by
  intro J z k j ctx h
  have w := a.pull k ctx
  have t := h.use.ofNat.ratDiv (m.pull k ctx).ofNat
  have q := (((ctx.const (1:Rat)).ratSub t).ratMul w.fst).ratAdd (t.ratMul w.snd)
  have low := (ctx.const (0:Rat)).ratLt w.fst
  have here := (ctx.const (0:Rat)).ratLt q
  exact (low.xor here).calc.same (fun i => by
    change (bit (c (k i)).1 ^^ bit (blend (alpha (u (k i)) (j i)) (c (k i)).1 (c (k i)).2))=_
    unfold moved
    rfl)

theorem size_code (a : Ready n s r) : Ready n s (fun i => stepSize (r i)) := by
  have b := a.snd.fst.sub a.fst.fst
  have p := pair_code a.fst.snd.snd a.snd.snd.snd
  have m := p.calc.getD (a.const ((0:Rat),(0:Rat))).calc
  exact b.binaryMin (blend_change m.use b)

theorem packet_code (h : Apply n s run) (x : Ready n s u) :
    Calc n s (fun i => packet (run i) (u i)) :=
  x.calc.pair (h.atArg x.calc)

theorem choose {l d : I → Record} (a : Ready n s r) (b : Ready n s l)
    (c : Ready n s d) : Ready n s (fun i => keep (r i) (l i) (d i)) :=
  b.snd.fst.ite (a.fst.pair b) (c.snd.fst.ite (b.pair c) (c.pair a.snd))

/-- Outside the small-interval exit, the only calls to the subprogram
are the two new endpoint evaluations. The selector sees stored records. -/
theorem jump_code (h : Apply n s run) (a : Ready n s r) :
    Ready n s (fun i => jump (run i) (r i)) := by
  have u : Ready n s (fun i => small (r i)) := a.snd.fst.le (a.fst.fst.add (a.const 1))
  apply Calc.use
  apply Calc.byCase u
  · let D := {i // small (r i)=false}
    have w := (a.calc.pre (@Subtype.val _ (fun i => small (r i)=false))).use
    have t := size_code w
    have q : Apply (fun i : D => n i.val) (fun i => s i.val) (fun i => run i.val) :=
      h.pull Subtype.val (PT.id (a.input.reindex Subtype.val))
    have first := packet_code q (w.fst.fst.add (t.sub (t.const 1)))
    have last := packet_code q (w.fst.fst.add t)
    apply cached (first.pair last)
    intro z ctx value
    exact (choose (w.after ctx) value.fst.use value.snd.use).calc.same
      (fun i => by rw [jump,ite_eq_right (fun e => Bool.false_ne_true (i.property.symm.trans e))];rfl)
  · exact (a.calc.pre Subtype.val).same (fun i => by rw [jump,ite_eq_left i.property])

theorem driver (h : Apply n s run) (top : Ready n s u) (fuel : Unary n s t) :
    Ready n s (fun i => advance (run i) (u i) (t i)) := by
  let b (i : I) := 4*digits (u i)+1
  have budget : Bounded n b := ((Bounded.const _ 4).times top.digits).plus (Bounded.const _ 1)
  obtain ⟨p,k⟩ := uniform h top.input budget
  have bound : Bounded n (fun i => p.atN (n i)) := ⟨p,fun _ => Nat.le_refl _⟩
  have cap := (budget.plus bound).plus (Bounded.const _ 1)
  have space (i : I) (j : Nat) (q : j≤u i) :
      Bit.width (packet (run i) j) ≤ b i+p.atN (n i)+1 := by
    have t : Bit.width j≤b i := by
      have := (width_nat j).2;have := digits_mono q;unfold b;omega
    rw [packet,width_pair]
    exact Nat.add_le_add (Nat.add_le_add t (k i _ t)) (Nat.le_refl _)
  have e := (packet_code h (top.const 0)).pair (packet_code h top)
  apply Calc.use
  apply fuel.loop (f:=fun i => jump (run i)) e ((cap.plus cap).plus (Bounded.const _ 1))
  · intro i j _
    change Bit.width (advance (run i) (u i) j)≤_
    obtain ⟨a,x,b,y,eq⟩ := saved (run i) (u i) j
    rw [eq,interval,width_pair]
    exact Nat.add_le_add (Nat.add_le_add (space _ _ x) (space _ _ y)) (Nat.le_refl _)
  · intro J z k m _ ctx v
    exact (jump_code (h.pull k ctx) v.use).calc
end Code
end Offline2087.Parametric
