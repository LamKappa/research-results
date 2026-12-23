import StaticCore.Perturb

namespace OnlineRTSP.Join
open Network
variable {V E : Type} [DecidableEq V] [DecidableEq E] {vs : List V}

theorem support_step (full : ∀ v, v ∈ vs) (vn : vs.Nodup)
    (l : List E) (small : Shorter V l) : Property V l := by
  classical
  intro p x w nd h nw
  suffices ∀ k : Nat, ∀ y : E → Rat, Feasible p l y →
      slackCount l (system vs p l) y ≤ k → Affordable p l w (weight l y w) from
    this _ x h (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro y good bound
    by_cases empty : l=[]
    · subst l;exact solve_empty good w
    by_cases delete : ∃ i ∈ l, y i=0 ∨ (p.ends i).1=(p.ends i).2
    · obtain ⟨i,m,c⟩ := delete
      exact drop_zero nd m good nw small c
    have price (e) (m : e ∈ l) : 0 < y e := by
      have nn := good.nn e m
      have neq : y e≠0 := fun p => delete ⟨_,m,.inl p⟩
      grind
    have noLoop (i) (m : i ∈ l) : (p.ends i).1≠(p.ends i).2 :=
      fun p => delete ⟨_,m,.inr p⟩
    by_cases contract : ∃ i ∈ l, 1 ≤ y i
    · obtain ⟨i,m,c⟩ := contract
      exact drop_big nd m good nw small (noLoop i m) c
    have unit (e) (m : e ∈ l) : y e<1 := by
      by_cases b : 1 ≤ y e
      · exact False.elim (contract ⟨e,m,b⟩)
      · grind
    by_cases split : ∃ c, Tight p l y c ∧ BothSides p l c
    · obtain ⟨c,t,b⟩ := split
      exact tight_reduction good small nd nw b t
    have no (c) (hit : Tight p l y c) : ¬BothSides p l c := fun q => split ⟨c,hit,q⟩
    obtain ⟨z,kernel⟩ := kernel_at_vertices nd empty good price unit noLoop no vs vn
    have stable := stationary full nd good price no kernel
    obtain ⟨q,active,noninc,i,m,lt⟩ := oriented_tangent stable kernel.1 nw
    have first : bill l (variableBound i).support q < 0 := by
      change bill l (point i) q < 0
      rwa [singleton_bill nd m]
    have start := (from_system full nd).mp good
    obtain ⟨t,pos,target,less⟩ := frontier start active (variable_mem vs p m) first
    have feasible := (from_system full nd).mpr target
    obtain ⟨f,res,low⟩ := ih _ (Nat.lt_of_lt_of_le less bound)
      (moveBy y q t) feasible (Nat.le_refl _)
    refine ⟨f,res,Rat.le_trans low ?_⟩
    rw [paid_move]
    have unit := Rat.mul_le_mul_of_nonneg_left noninc (Rat.le_of_lt pos)
    grind

/-- A finite rational proof of the T-join dominant. Edge names are
    independent of endpoints, so parallel copies are allowed. No metric
    condition, primal optimum, or external matching theorem is assumed. -/
theorem odd_cut_integral (full : ∀ v, v ∈ vs) (vn : vs.Nodup) (l : List E) :
    Property V l := by
  suffices ∀ k : Nat, ∀ u : List E, u.length=k → Property V u from
    this _ l rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro u e
    apply support_step full vn
    intro v h
    exact ih _ (by omega : v.length<n) v rfl

theorem joins_below {l : List E} (full : ∀ v, v ∈ vs) (vn : vs.Nodup)
    (nd : l.Nodup) {p : Instance V E} {x w : E → Rat} (good : Feasible p l x)
    (nw : ∀ i ∈ l, 0 ≤ w i) :
    ∃ f : Mask E, Solves p l f ∧ sumOn (l.filter f) w ≤ weight l x w := by
  obtain ⟨f,v,c⟩ := odd_cut_integral full vn l p x w nd good nw
  exact ⟨f,v,by rwa [sum_mask]⟩

end OnlineRTSP.Join
