import Candidate.Uniform
namespace OnlineRTSP
variable {n k : Nat} {d : Data n} {r s : Calendar n} {u t h : Rat}

theorem common_wake_le (seen : SameUntil r s h) (nt : 0 ≤ t) (early : wake r t ≤ h) :
    wake s t ≤ wake r t := by
  obtain ⟨_,_,_,e⟩ := wake_spec r nt
  have q := wake_spec s nt
  rcases e with e|⟨i,l,eq⟩
  · rw [e];exact q.2.1
  · have e := seen i
    have b : r i ≤ h := by grind
    have a : s i=r i := by
      unfold Released at e
      split at e <;> split at e <;> grind
    rw [←eq,←a];exact q.2.2.1 i (by grind)

theorem common_wake (seen : SameUntil r s h) (nt : 0 ≤ t) :
    (wake r t=wake s t ∧ wake r t ≤ h) ∨ (h < wake r t ∧ h < wake s t) := by
  have b : SameUntil s r h := fun i => (seen i).symm
  by_cases e : wake r t ≤ h
  · have l := common_wake_le seen nt e
    have v := common_wake_le b nt (Rat.le_trans l e)
    exact .inl ⟨by grind,e⟩
  · have f := common_wake_le b nt
    right;grind

theorem Timely.empty {w : Log n} (later : Timely t w) (horizon : h < t) :
    through h w = [] := by
  cases w with
  | nil => rfl
  | cons a l =>
    have p := later.1
    rw [through]
    split <;> grind

theorem timed_cut {w : Log n} (rest : Timely u w) (next : h < u) (plan : Log n) :
    through h (before u plan ++ w) = through h plan := by
  induction plan with
  | nil => exact rest.empty next
  | cons a l ih =>
    by_cases e : a.atTime ≤ h
    · have y : a.atTime < u := by grind
      simpa [before,List.takeWhile,y,through,e] using congrArg (List.cons a) ih
    · by_cases x : a.atTime < u <;>
        simp [before,List.takeWhile,x,through,e,rest.empty next]

theorem timed_join (eq : u ≤ h) (plan w : Log n) :
    through h (before u plan ++ w) = before u plan ++ through h w := by
  induction plan with
  | nil => rfl
  | cons a l ih =>
    by_cases x : a.atTime < u
    · have y : a.atTime ≤ h := by grind
      simpa [before,List.takeWhile,x,through,y] using congrArg (List.cons a) ih
    · simp [before,List.takeWhile,x]

/-- No causality of an ideal policy is assumed. The two runs use one
    finite-control machine, one public input and one private seed. Even if
    the next two interrupts differ, no ensuing buffer reaches into the past. -/
theorem Execution.causal {vm : Machine} {seed : Seed k} {w w' : Log n} {e e' : Nat}
    (x : Execution vm d seed r t w e) (y : Execution vm d seed s t w' e')
    (nt : 0 ≤ t) (seen : SameUntil r s h) :
    through h w = through h w' := by
  by_cases past : h < t
  · rw [(x.ordered nt).empty past,(y.ordered nt).empty past]
  have le : t ≤ h := by grind
  clear past
  induction x generalizing s w' e' with
  | @close t plan ticks closed ok p =>
    have snap : Released r t = Released s t := funext (seen.mono le)
    cases y with
    | close done _ q =>
      rw [snap] at p
      obtain ⟨_,u⟩ := p.unique q
      rw [putLog_cancellable u]
    | part openJobs => rw [snap] at closed;contradiction
  | @part t plan ticks w e openJobs ok p rest ih =>
    have snap : Released r t = Released s t := funext (seen.mono le)
    cases y with
    | close done => rw [snap] at openJobs;contradiction
    | @part _ plan' _ w' _ _ _ q later =>
      rw [snap] at p
      obtain ⟨_,u⟩ := p.unique q
      obtain rfl := putLog_cancellable u
      have n := Rat.le_trans nt (Rat.le_of_lt (wake_spec r nt).1)
      rcases common_wake seen nt with ⟨eq,hit⟩|⟨a,b⟩
      · rw [←eq] at later
        rw [←eq,timed_join hit,timed_join hit,ih later n seen hit]
      · have m := Rat.le_trans nt (Rat.le_of_lt (wake_spec s nt).1)
        rw [timed_cut (rest.ordered n) a,timed_cut (later.ordered m) b]

theorem runs_causal {vm : Machine} {poly : Poly} {seed : Seed k} {f : Calendar n → Log n}
    (impl : ∀ r, Valid r → RunsIn vm poly d seed r (f r)) : Knows f := by
  intro r s hr hs t seen
  obtain ⟨_,a,_⟩ := impl r hr
  obtain ⟨_,b,_⟩ := impl s hs
  exact a.causal b Rat.le_refl seen

end OnlineRTSP
