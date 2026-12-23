import Candidate.ObservationCredit
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}


theorem credit_ongoing {H W b debit future Z : Rat} {l : List Check}
    (empty : future ≤ b-debit+Z)
    (base : H+W+future ≤ b+Z)
    (seen : ∀ x ∈ l, x.2.2+future ≤ b-x.1+Z) :
    keepCredit H debit W l+future ≤ b-debit+Z := by
  have h : keepCredit H debit W l ≤ b-debit+Z-future := by
    unfold keepCredit;rw [Route.Tariff.maxFold]
    refine ⟨by grind,?_⟩
    intro z m;obtain ⟨a,w,rfl⟩ := List.mem_map.mp m
    have := seen _ w;grind
  grind

theorem credit_wait {H b wait future Z : Rat}
    (empty : future ≤ b-wait+Z) (base : H+future ≤ b+Z) :
    max 0 (H-wait)+future ≤ b-wait+Z := by grind

def finishHere (d : Space V) (o : V) (r : V → Rat) (T : Episode V) :=
  if T.2.2.all (fun x => decide (r x ≤ T.1)) then
    (T.1+via d o o T.2.2,T.2.1++Drive.carry d o o T.1 T.2.2,[])
  else T

omit [DecidableEq V] in
theorem Closed.settle (v : Closed d o left r time T) :
    Closed d o left r time (finishHere d o r T) ∧
      T.1 ≤ (finishHere d o r T).1 ∧
      (finishHere d o r T).1+via d o o (finishHere d o r T).2.2=T.1+via d o o T.2.2 ∧
      ((finishHere d o r T).2.2≠[] → ∃ x ∈ T.2.2, T.1<r x) := by
  rw [finishHere]
  split
  · rename_i k
    have h : ∀ x ∈ T.2.2, r x ≤ T.1 := by simpa using k
    have later := Route.via_pos d o o T.2.2
    refine ⟨⟨v.1.thenRun (Drive.carry_run o o d h),?_⟩,?_,?_,fun no => False.elim (no rfl)⟩
    · dsimp only;rw [Drive.done_append,Drive.carry_done,List.append_nil];exact v.2
    · dsimp only;grind
    · dsimp only;rw [via_nil,d.diag,Rat.add_zero]
  · rename_i miss
    refine ⟨v,Rat.le_refl,rfl,?_⟩
    intro _
    apply Classical.byContradiction;intro n
    apply miss;apply List.all_eq_true.mpr
    intro i k;apply decide_eq_true
    have w : ¬T.1 < r i := fun h => n ⟨i,k,h⟩
    grind

def rollOut (d : Space V) (o : V) (r : V → Rat) (g : Tour V) : Tour V :=
  (finishHere d o r g.1,g.2)

omit [DecidableEq V] in
theorem same_finish {now : Rat} (seen : Drive.See r r' now)
    {x y : Tour V} (same : Consistent now x y)
    (rev : Consistent now y x) (a : Closed d o left r time x.1) (_b : Closed d o left r' time y.1) :
    Consistent now (rollOut d o r x) (rollOut d o r' y) := by
  by_cases h : x.1.1 ≤ now
  · have eq := same.2 h;subst y
    have u : finishHere d o r x.1=finishHere d o r' x.1 := by
      simp only [finishHere,fun v => seen v _ h]
    rw [rollOut,rollOut,u];exact ⟨rfl,fun _ => rfl⟩
  · have far : now < x.1.1 := by grind
    have bound : now < y.1.1 := by
      apply Classical.byContradiction;intro no
      have e : y.1.1 ≤ now := by grind
      rw [rev.2 e] at e;contradiction
    have ignore (t : Episode V) (r : V → Rat) (nt : now<t.1) :
        Drive.throughTime now (finishHere d o r t).2.1=Drive.throughTime now t.2.1 := by
      rw [finishHere];split
      · rename_i p
        have h : ∀ x ∈ t.2.2, r x ≤ t.1 := by simpa using p
        exact Drive.through_ignore _ _ ((Drive.carry_run o o d h).future nt)
      · rfl
    exact ⟨(ignore x.1 r far).trans (same.1.trans (ignore y.1 r' bound).symm),
      fun e => False.elim (h (Rat.le_trans a.settle.2.1 e))⟩
end OnlineRTSP.Refill
