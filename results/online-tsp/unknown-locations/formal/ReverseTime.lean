import CopiesTime
namespace UnknownLocations.Reverse
open OnlineRTSP.Stack OnlineRTSP.Bit Cost Observed

variable {I : Type} {n : I → Nat} {s : I → Expr} {u : I → List Job}
    {Z : List Job → Log} {β η : Rat} {k : Nat}

theorem trial_time (k : Nat) (z : Trial) (c : Necessary Z β) (rp : Replay Z)
    (h : Ready n s u) (m : ∀ i, Calendar (u i)) (sep : ∀ i, Separated (u i)) :
    Ready n s (fun i => testLog k Z (u i) z) := by
  have pos (i) : 0 ≤ scale (u i) := by
    obtain ⟨⟨_,p,e⟩,mn⟩ := Paper.H_ok (u i)
    exact (scale_bounds (m i) (sep i) p e mn).1
  have leaf (i) : 0 ≤ twig (u i) k := by
    have z := Rat.mul_nonneg (show (0:Rat) ≤ 2 by grind) (Rat.natCast_nonneg (a:=k))
    have y := Rat.mul_nonneg z (Rat.natCast_nonneg (a:=(u i).length))
    rw [twig,Rat.div_def]
    apply Rat.mul_nonneg (pos i)
    by_cases e : 2*(k:Rat)*(u i).length=0
    · rw [e];simp
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (by grind))
  have old := copies_time (List.range k) false h
  cases z with
  | none =>
    have ins := input_time (twig_time k h) (h.const 0) old
    exact parse_time old (simulate c rp ins (fun i => valid_old (m i) (leaf i)))
  | some aq =>
    rcases aq with ⟨a,q⟩
    have vs := old.append (copies_time (suffixIdx k q) true h)
    have clock := (h.const (a:Rat)).ratMul (scale_time h)
    have ins := input_time (twig_time k h) clock vs
    exact marked_old vs (simulate c rp ins (fun i =>
      valid_both (m i) (leaf i) (Rat.mul_nonneg Rat.natCast_nonneg (pos i))))

theorem pool_time (k : Nat) (c : Necessary Z β) (rp : Replay Z)
    (h : Ready n s u) (m : ∀ i, Calendar (u i)) (sep : ∀ i, Separated (u i)) :
    Ready n s (fun i => pool k (testLog k Z (u i))) := by
  have all (ts : List Trial) : Ready n s (fun i =>
      ts.flatMap fun z => (List.range k).map (fun j => groupOrder j (testLog k Z (u i) z))) := by
    induction ts with
    | nil => exact h.nil _
    | cons z l ih =>
      have t := trial_time k z c rp h m sep
      have line := (h.const (List.range k)).mapWith (fun i j => groupOrder j (testLog k Z (u i) z))
         (fun j ctx => filter_time (t.inMap ctx) j)
      exact line.append ih
  exact all (tests k)

theorem pick_time {l : I → List (List Job)} (h : Ready n s u) (a : Ready n s l) :
    Ready n s (fun i => pick (u i) (l i)) := by
  apply rightScan a (fun i => pick (u i)) h
  · apply ((h.cons a).bound.reindex OnlineRTSP.Bit.Visit.i).le
    intro j
    apply width_mem
    rcases List.mem_cons.mp (pick_spec (u j.i) j.prev.reverse).1 with e|e
    · exact List.mem_cons.mpr (.inl e)
    · have b := List.mem_reverse.mp e
      exact List.mem_cons.mpr (.inr (by rw [show l j.i = _ from List.reverse_reverse _ |>.symm];
                                          exact List.mem_reverse.mpr (by rw [j.eq];simp [b])))
  · intro z x rest _
    have a := walk_time (x.const depot) x
    have b := walk_time (x.const depot) rest
    exact ((a.ratLe b).ite x rest).same (fun _ => by rw [pick];simp only [decide_eq_true_eq])

theorem solver_time (k : Nat) (c : Necessary Z β) (rp : Replay Z) :
    StaticProgram (solveStatic k Z) := by
  let tab := fun i : MatIndex => matrix i.val
  have inp : Ready (fun i => width (tab i)) (fun i => encode (tab i)) tab :=
    Ready.id (Bounded.base _)
  have h := canon_time inp
  have g := pool_time k c rp h (fun i => canon_cal i.property) (fun i => canon_sep i.property)
  exact (pick_time h g).mapWith (fun _ => Job.id) (fun a _ => (job a).fst)

def StaticRate (α : Rat) := ∃ f : Solver, Plain α f ∧ Standalone f

theorem reverse_fixed (c : Necessary Z β) (rp : Replay Z) (hb : 1 ≤ β)
    (hk : 0 < k) (slack : β+4 ≤ (k:Rat)*η) :
    Plain (β-1+η) (solveStatic k Z) ∧ Standalone (solveStatic k Z) :=
  ⟨translated c hb hk slack,unwrapped (solver_time k c rp)⟩
#print axioms reverse_fixed
end UnknownLocations.Reverse
