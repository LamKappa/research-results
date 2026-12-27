import Candidate.Offline2087.ScaleEnds
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment Growth

/-! The physical part of (D1). The only hypotheses are the input root
cuts, the metric, nonnegative data and a known diameter bound. -/
namespace Request
variable {V : Type} [DecidableEq V] {q : Request V}

omit [DecidableEq V] in
theorem dark {d : Space V} (h : ∀ x y, d.d x y = 0) (o : V) (l : List V) :
    via d o o l=0 := by
  unfold via Network.length
  exact Eq.trans (sumOn_congr _ (g:=fun _ => 0) (fun _ _ => h ..)) (all_zero _)

omit [DecidableEq V] in
theorem Valid.lightness (h : q.Valid) (u : q.illuminated=false) :
    ∀ x y, q.d.d x y=0 := by
  intro x y
  have k := List.any_eq_false.mp u (x,y) (in_complete.mpr ⟨h.full x,h.full y⟩)
  change ¬ decide (0<q.d.d x y)=true at k
  have s := q.d.pos x y;grind

theorem Valid.positive (h : q.Valid) (u : q.illuminated=true) :
    Perturbation q.d q.changed q.F q.D := by
  obtain ⟨e,_,m⟩ := List.any_eq_true.mp u
  exact perturbation q.d q.F h.cuts.nn h.full h.diameter
    ⟨e.1,e.2,of_decide_eq_true m⟩ q.R_pos q.amount_le

omit [DecidableEq V] in
theorem Valid.budget (h : q.Valid) : 0 ≤ 2*price q.d q.F + 14*q.D := by
  have a : 0 ≤ price q.d q.F :=
    nn_sum (fun e m => Rat.mul_nonneg (h.cuts.nn e m) (q.d.pos ..))
  have b := h.nonnegative
  grind

theorem Valid.succeeds (h : q.Valid) :
    Succeeds q.vs q.d q.p q.root q.target (2*price q.d q.F+14*q.D) q.order := by
  unfold order
  split
  · next k =>
    exact ⟨Rat.le_trans k (gain_nn h.nonneg _),by rw [via_nil,q.d.diag];exact h.budget⟩
  · next k =>
    split
    · next m =>
      have z := h.positive m
      obtain ⟨lam,l,a,r,c,low,high⟩ := h.paired z (by grind)
      have eq := neighbors_suffice h.full a (fun _ _ => Rat.natCast_nonneg) h.cuts h.zero_root
        h.diameter (fun _ _ => c _) r (fun e => Rat.le_of_lt (z.strict e)) z.invoice low high
      obtain ⟨paid,amount⟩ := eq
      change q.promised ≤ gain q.vs q.scaled _ at paid
      rw [h.transfer,h.promised] at paid
      exact ⟨Rat.le_of_mul_le_mul_left paid q.gainScale_pos,amount⟩
    · next m =>
      have u : q.illuminated=false := by grind
      have all : gain q.vs q.p (q.root::q.vs)=sumOn q.vs q.p :=
        sumOn_congr q.vs (fun _ w => ite_eq_left (.tail _ w))
      exact ⟨by rw [all];exact h.all,by rw [dark (h.lightness u)];exact h.budget⟩

theorem D1 (h : q.Valid) :
    endpoint q.root (q.order++[q.root])=q.root ∧
    sumOn (moves q.root (q.order++[q.root])) (fare q.d) ≤ 2*price q.d q.F + 14*q.D ∧
    quota q.vs q.p q.y ≤ gain q.vs q.p (q.root::q.order) :=
  closes h.succeeds

end Request
end Offline2087.Quota
