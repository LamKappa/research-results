import Candidate.Offline2087.Events
namespace Offline2087.Growth.Instance
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} {i : Instance V} {s : State V} {e : Edge V} {C : Side V}

theorem step_dual (i : Instance V) (s : State V) :
    (i.step s).dual=(i.piece s).lots++s.dual := by
  unfold step;dsimp only;split <;> rfl

theorem new_load (i : Instance V) (s : State V) (e : Edge V) :
    Quota.load (i.step s).dual e = i.dt s * i.rate s e + Quota.load s.dual e := by
  rw [step_dual];exact load_step ..

theorem growth_budget (a : i.Input) (t : i.Accurate s) :
    Budget i.vs i.root (i.step s).dual i.p i.lam ∧
    laminar (i.step s).dual s.groups ∧
    ∀ C ∈ s.groups, debt i.vs (i.step s).dual C =
      (if (i.active s).any (fun U => inside i.vs U C) then i.dt s else 0)+debt i.vs s.dual C := by
  rw [step_dual]
  apply extend_group a.full t.dual t.parts.parts t.compatible (i.active s)
    List.filter_sublist (duration t)
  intro S h b
  have v := next_sleep h b
  unfold bank at v;grind

theorem price_safe (a : i.Input) (t : i.Accurate s) (e : Edge V) :
    Quota.load (i.step s).dual e ≤ i.c e := by
  rw [new_load]
  by_cases b : 0 < i.rate s e
  · have u := Rat.mul_le_mul_of_nonneg_right (next_edge a b) (Rat.le_of_lt b)
    rw [delay,Rat.div_mul_cancel (Rat.ne_of_gt b)] at u
    grind
  · have p : 0 ≤ i.rate s e := speed_nn .. 
    rw [show i.rate s e=0 by grind,Rat.mul_zero,Rat.zero_add]
    exact t.budget e

theorem old_tight (t : i.Accurate s) (h : e ∈ s.bought) :
    Quota.load (i.step s).dual e=i.c e := by
  have z : i.rate s e=0 :=
    stays (fun C m => t.parts.confined C m e h) (fun _ m => (List.mem_filter.mp m).1)
  rw [new_load,z,Rat.mul_zero,Rat.zero_add,t.tight e h]

theorem buy (h : (i.winner s).1=some e) :
    openEdge s.groups e ∧ Quota.load (i.step s).dual e=i.c e := by
  rcases winner_event i s with ⟨u,p,m,b⟩|⟨q,_⟩
  · have eq := Option.some.inj (m.symm.trans h)
    subst u
    refine ⟨speed_open (fun _ m => (List.mem_filter.mp m).1) p,?_⟩
    rw [new_load,b,delay,Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind
  · rw [q] at h;contradiction

theorem sleep_now (t : i.Accurate s) (m : C ∈ i.inactive s) :
    Saturated i.vs i.root i.p s.dual i.lam C := by
  have z := (List.mem_filter.mp m).2
  unfold burning bank at z
  have b : C i.root=false := by grind
  have u := t.dual.localBound C b
  exact ⟨b,by grind⟩

theorem round (a : i.Input) (t : i.Accurate s) : i.Accurate (i.step s) := by
  obtain ⟨k,v,_⟩ := growth_budget a t
  refine ⟨?_,?_,k,price_safe a t,?_,?_⟩
  · unfold step;dsimp only
    split
    · exact t.parts
    · next e h => exact t.parts.merge a.full (buy h).1
  · have eq : (i.step s).groups =
        match (i.winner s).1 with
        | none => s.groups
        | some e => fuse s.groups e := by unfold step;dsimp only;cases (i.winner s).1 <;> rfl
    rw [eq]
    split
    · exact v
    · next e h =>
      obtain ⟨x,y,l,m⟩ := t.parts.parts.split (buy h).1
      exact laminar_fused m v
  · intro e m
    unfold step at m;dsimp only at m
    split at m
    · exact old_tight t m
    · next f h =>
      rcases List.mem_cons.mp m with rfl|x
      · exact (buy h).2
      · exact old_tight t x
  · intro C m
    have eq : (i.step s).asleep=i.inactive s++s.asleep := by
      unfold step;dsimp only;split <;> rfl
    rw [eq] at m
    rw [step_dual] at k ⊢
    apply still_full (duration t) (i.active s) k
    exact (List.mem_append.mp m).elim (sleep_now t) (t.closed _)

variable [DecidableEq V]

theorem initial_accurate (a : i.Input) : i.Accurate (empty i.vs) := by
  refine ⟨initial a.full a.unique,?_,⟨?_,?_⟩,a.fees,?_,?_⟩
  · intro _ _ _ m;contradiction
  · intro _ m;contradiction
  · intro C _
    apply Rat.mul_nonneg a.nn
    apply nn_sum;intro v _
    split
    · exact a.gains _
    · exact Rat.le_refl
  · intro _ m;contradiction
  · intro _ m;contradiction

end Offline2087.Growth.Instance
