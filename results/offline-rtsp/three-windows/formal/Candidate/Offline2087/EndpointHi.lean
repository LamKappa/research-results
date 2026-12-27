import Candidate.Offline2087.Duration

/-! The high trial keeps every strictly positive prize. -/
namespace Offline2087.Growth.Instance
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} [DecidableEq V] {i : Instance V}

theorem started_spent (a : i.Input) {D : Rat} (fees : ∀ e, i.c e ≤ D) :
    amount i.run.dual ≤ (i.vs.length:Rat)*D := by
  have m : amount i.run.dual ≤ (i.vs.length:Rat)*homeAmount i.root i.run.dual :=
    (totals a _).1
  have b : homeAmount i.root i.run.dual ≤ D := (history_properties a fees _).2.1
  exact Rat.le_trans m (Rat.mul_le_mul_of_nonneg_left b Rat.natCast_nonneg)

theorem big_retains (a : i.Input) {D : Rat} (fees : ∀ e, i.c e ≤ D)
    (large : ∀ v, 0 < i.p v → (i.vs.length:Rat)*D < i.lam*i.p v)
    (x : V) (px : 0 < i.p x) :
    x ∈ i.root::vertices i.run.read.out := by
  have t := done a
  have q := outcome a
  have s := (q.pruned t.1.dual).unused
  by_cases m : x ∈ i.root::vertices i.run.read.out
  · exact m
  · let Z := absent i.root i.run.read.out
    have k : Z x=true := decide_eq_true m
    have nn (v : V) (_ : v ∈ i.vs) : 0 ≤ if Z v then i.p v else 0 := by
      split
      · exact a.gains _
      · exact Rat.le_refl
    have u : i.p x ≤ region i.vs i.p Z := by
      have := member_le nn (a.full x)
      rwa [ite_eq_left k] at this
    have f := Rat.mul_le_mul_of_nonneg_left u a.nn
    have c := tot_nonneg t.1.dual.nn i.vs Z
    have e : debt i.vs i.run.dual Z=i.lam*region i.vs i.p Z := s.2
    rw [e] at c
    have b := large x px
    have w := started_spent a fees
    grind

theorem high_trial (a : i.Input) {D : Rat} (fees : ∀ e, i.c e ≤ D)
    (large : ∀ v, 0 < i.p v → (i.vs.length:Rat)*D < i.lam*i.p v)
    {y : V → Rat} (c : ∀ v ∈ i.vs, y v ≤ 1) :
    quota i.vs i.p y ≤ prize i.vs i.p i.root i.run.read.out := by
  apply sumOn_mono
  intro v m
  have w := Rat.mul_le_mul_of_nonneg_left (c _ m) (a.gains v)
  rw [Rat.mul_one] at w
  by_cases k : 0 < i.p v
  · rw [ite_eq_left (big_retains a fees large v k)];exact w
  · split <;> grind

end Offline2087.Growth.Instance
