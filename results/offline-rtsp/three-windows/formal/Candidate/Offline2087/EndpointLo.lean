import Candidate.Offline2087.EndpointHi
namespace Offline2087.Growth.Instance
open OnlineRTSP OnlineRTSP.Network Quota Payment
open OnlineRTSP.Bit (repeatN)
variable {V : Type} [DecidableEq V] {s : State V} {i : Instance V}

def allStopped (i : Instance V) (s : State V) :=
  ∀ v, v ≠ i.root → single v ∈ s.asleep
def Before (i : Instance V) (s : State V) :=
  s.groups=singles i.vs ∧ ∀ C ∈ i.active s, debt i.vs s.dual C = homeAmount i.root s.dual
def Small (i : Instance V) := ∀ e, 2*i.lam*sumOn i.vs i.p < i.c e

omit [DecidableEq V] in
theorem sleep_monotone (i : Instance V) (s : State V) : s.asleep ⊆ (i.step s).asleep := by
  rw [step_sleep];exact fun _ m => List.mem_append_right _ m

omit [DecidableEq V] in
theorem within (a : i.Input) (C : Side V) : region i.vs i.p C ≤ sumOn i.vs i.p := by
  apply sumOn_mono;intro v _
  split
  · exact Rat.le_refl
  · exact a.gains v

theorem early_step (a : i.Input) (t : i.Accurate s)
    (prior : ∀ e, Quota.load s.dual e ≤ 2*homeAmount i.root s.dual)
    (small : i.Small) (q : i.Before s) :
    i.allStopped (i.step s) ∨ i.Before (i.step s) := by
  have paid (C) (m : C ∈ i.active s) :
      debt i.vs (i.step s).dual C=homeAmount i.root (i.step s).dual := by
    have hit : (i.active s).any (fun U => inside i.vs U C)=true :=
      List.any_eq_true.mpr ⟨C,m,(inside_full a.full C C).mpr (fun _ h => h)⟩
    rw [(growth_budget a t).2.2 C (List.mem_filter.mp m).1,ite_eq_left hit,q.2 C m,root_step t]
  cases e : (i.winner s).1 with
  | none =>
    have g : (i.step s).groups=s.groups := by unfold step;dsimp only;rw [e]
    right
    refine ⟨g.trans q.1,?_⟩
    intro C m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    rw [g] at u
    exact paid C (List.mem_filter.mpr ⟨u,nonrevival t v⟩)
  | some edge =>
    left
    intro v away
    have h : single v ∈ s.groups := by
      rw [q.1];exact List.mem_map.mpr ⟨v,a.full _,rfl⟩
    have f : single v i.root=false := decide_eq_false (Ne.symm away)
    rw [step_sleep]
    apply List.mem_append_left
    apply List.mem_filter.mpr
    refine ⟨h,?_⟩
    by_cases m : i.burning s (single v)=true
    · have c := (growth_budget a t).1.localBound _ f
      rw [paid _ (List.mem_filter.mpr ⟨h,m⟩)] at c
      have l := load_limited t edge (prior edge)
      rw [(buy e).2] at l
      have k := Rat.mul_le_mul_of_nonneg_left (within a (single v)) a.nn
      have price := small edge
      grind
    · grind

theorem first_events (a : i.Input) (small : i.Small) (n : Nat) :
    let s := repeatN i.step (empty i.vs) n
    i.allStopped s ∨ i.Before s := by
  induction n with
  | zero => exact .inr ⟨rfl,fun _ _ => rfl⟩
  | succ k ih =>
    rcases ih with h|h
    · exact .inl (fun v m => sleep_monotone i _ (h v m))
    exact early_step a (run_state a (initial_accurate a) k) (totals a k).2 small h

theorem initial_stops (a : i.Input) (small : i.Small) : i.allStopped i.run := by
  have t : i.allStopped i.run ∨ i.Before i.run := first_events a small _
  rcases t with p|p
  · exact p
  intro v h
  have e := (done a).2 (v,i.root)
  have m : single v ∈ i.run.groups := by
    rw [p.1];exact List.mem_map.mpr ⟨v,a.full _,rfl⟩
  exact False.elim (e ⟨_,m,by simp [crosses,single,Ne.symm h]⟩)

end Offline2087.Growth.Instance
