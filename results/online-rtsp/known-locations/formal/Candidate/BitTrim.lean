import Candidate.ReplayBits
namespace OnlineRTSP.Bit
open Stack
variable {k : Nat}

theorem trim_active (l : Log k) (e : Record (Act k)) {a : Nat} (z : countJobs l<a) :
    trim a (l++[e]) = trim a l++[e] := by
  induction l generalizing a with
  | nil =>
    cases a with
    | zero => omega
    | succ a => rcases e with ⟨t,y⟩;cases y <;> cases a <;> rfl
  | cons f l ih =>
    cases a with
    | zero => omega
    | succ a =>
      rcases f with ⟨t,y⟩
      cases y with
      | go x => exact congrArg (List.cons _) (ih z)
      | job j => exact congrArg (List.cons _) (ih (Nat.lt_of_succ_lt_succ z))

theorem item_count (l : Log k) (e : Record (Act k)) :
    countJobs (l++[e])=countJobs l+(if decide (tagAct e.item%2=1) then 1 else 0) := by
  rcases e with ⟨t,a⟩
  cases a <;> simp only [countJobs,realize_append,jobs_append,List.length_append,travel_even,job_odd]
    <;> rfl

theorem count_le (l : Log k) : countJobs l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    rcases e with ⟨t,a⟩
    cases a
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem trim_increment (l : Log k) (e : Record (Act k)) :
    (if decide (k ≤ countJobs l) then entries (trim k l)
      else entries (trim k l)++[flatAction e])=entries (trim k (l++[e])) := by
  by_cases q : k ≤ countJobs l
  · rw [trim_stays l _ q,decide_eq_true q];rfl
  · rw [trim_active l e (by omega),decide_eq_false q]
    simp only [entries,List.map_append,List.map_cons,List.map_nil,Bool.false_eq_true,ite_false]

theorem trim_size (l : Log k) :
    width (countJobs l,entries (trim k l)) ≤ 5*width (entries l)+6 := by
  rw [width_pair]
  have := width_small (countJobs l)
  have := count_le l
  have := (size_short l).count
  have e : width (entries (trim k l)) ≤ width (entries l) := by
    obtain ⟨t,h⟩ := trim_prefix k l
    have a := width_append (entries (trim k l)) (entries t)
    have := width_length (entries t)
    have f : entries (trim k l)++entries t = entries l := by
      rw [entries,entries,←List.map_append,←h];rfl
    rw [f] at a;omega
  omega

variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)} {w : ∀ i, Log (m i)}

theorem Script.trim (h : Script n s w) (len : Ready n s m) :
    Script n s (fun i => OnlineRTSP.trim (m i) (w i)) := by
  let F := fun i (l : Log (m i)) => (countJobs l,entries (OnlineRTSP.trim (m i) l))
  have size : Bounded (fun j : Visit w => n j.i) (fun j => width (j.prefixValue F)) := by
    apply (((Bounded.const n 5).times h.values.bound).plus (Bounded.const _ 6) |>.reindex Visit.i).le
    intro j
    apply Nat.le_trans (trim_size j.prev)
    have t : width (entries j.prev) ≤ width (entries (w j.i)) := j.widthPrev (fun _ => flatAction)
    omega
  have all : Ready n s (fun i => F i (w i)) := by
    refine h.list.scan F ?_ size ?_
    · apply (len.const ((0:Nat),([] : List (Rat × Nat)))).same
      intro i;unfold F;cases m i <;> rfl
    · intro z a v ctx
      have c := v.fst.add (a.snd.parity.ite (a.const 1) (a.const 0))
      have p := ((len.pull Visit.i ctx).le v.fst).ite v.snd (v.snd.append (a.cons (a.nil _)))
      exact (c.pair p).same (fun j => Prod.ext (item_count j.prev j.a).symm (trim_increment j.prev j.a))
  exact all.snd

theorem Access.shorten (h : Access n s m d r) (code : Script n s w) :
    Script n s (fun i => shortened (d i) (w i)) := by
  have t := code.trim h.dim.value
  have q := h.makespan t
  have home : Script n s (fun i => ([⟨OnlineRTSP.makespan (d i) (OnlineRTSP.trim (m i) (w i)),
      .go none⟩] : Log (m i))) := (q.pair (q.const 0)).cons (q.nil _)
  exact t.join home
end OnlineRTSP.Bit
