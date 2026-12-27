import Candidate.BitDrive
namespace OnlineRTSP.Bit
open Stack

variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)} {w : ∀ i, Log (m i)}

theorem drive_bound (a b : I → Nat) (h : Bounded n a) (g : Bounded n b) :
    Bounded n (fun i => drivingBudget (a i) (b i)) :=
  (((g.plus (Bounded.const _ 1)).plus h).plus
    (g.times (((Bounded.const _ 2).times h).plus (Bounded.const _ 4)))).plus
    ((Bounded.const _ 2).times g)

theorem car_bound (a b : I → Nat) (h : Bounded n a) (g : Bounded n b) :
    Bounded n (fun i => stateBudget (a i) (b i)) := by
  have k := drive_bound a b h g
  have first := ((Bounded.const _ 4).times h).plus (Bounded.const _ 5)
  have second := ((Bounded.const _ 8).times k).plus (Bounded.const _ 7)
  have due := ((((Bounded.const _ 4).times h).plus (Bounded.const _ 6)).times h).plus (Bounded.const _ 1)
  have log := (((((Bounded.const _ 8).times k).plus ((Bounded.const _ 8).times h)).plus
    (Bounded.const _ 14)).times k).plus (Bounded.const _ 1)
  exact (first.plus ((second.plus ((due.plus log).plus (Bounded.const _ 1))).plus
      (Bounded.const _ 1))).plus (Bounded.const _ 1)

theorem Access.project (h : Access n s m d r) (code : Script n s w) :
    Script n s (fun i => OnlineRTSP.project (d i) (r i) (w i)) := by
  let l := fun i => legs none (w i)
  let F := fun i (v : Flights (m i)) => poseBits (state (d i) (r i) v)
  have input := code.legList h.dim.bound
  have size : Bounded (fun j : Visit l => n j.i) (fun j => width (j.prefixValue F)) := by
    apply ((car_bound _ _ h.cap code.values.bound).reindex Visit.i).le
    intro j
    have z := size_short (w j.i)
    have len : j.prev.length ≤ width (entries (w j.i)) :=
      Nat.le_trans j.steps (Nat.le_trans (legs_length ..) z.count)
    apply state_width _ _ (dimension (d j.i) (r j.i)) j.prev len
    intro e a
    have p : e ∈ l j.i := by rw [j.eq];exact List.mem_append_left _ a
    exact legs_stamp none (w j.i) z.stamps e p
  have out : Ready n s (fun i => F i (l i)) := by
    refine input.scan F ?_ size ?_
    · have v := h.dim.indices.values
      exact (v.const (0:Nat)).pair ((v.const (0:Rat)).pair (v.pair (v.nil _)))
    · intro z a old ctx
      have next := (h.pull Visit.i ctx).drive
        (p:=fun j => state (d j.i) (r j.i) j.prev) (e:=fun j => j.a)
        (fun _ => state_owed ..) old a
      exact next.same (fun j => by simp only [Visit.extension,F,state,List.foldl_append,
        List.foldl_cons,List.foldl_nil])
  apply out.snd.snd.snd.same
  intro i
  simp only [F,poseBits,state,drive_log,garage,List.nil_append,l,OnlineRTSP.project,entries]

end OnlineRTSP.Bit
