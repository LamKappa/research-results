import RP.SF165.Rate.MixedBounds

namespace R65.Rate

variable {m : W3} {s f x y : Three ℚ} {U V : ℚ}

theorem W3.cond (hm : m.Good) (p : Prop) [Decidable p]
    (h : U ≤ m.avg x) :
    (if p then 0 else U) ≤ m.avg (fun i => if p then 0 else x i) := by
  rw [W3.avg_ite]
  split
  · exact (m.avg_const hm _).ge
  exact h

theorem Pair.reg_avg (hm : m.Good) (p : Pair) (pr wide sender : Bool) (s : Three ℚ)
    (hu : U ≤ m.avg x) (hv : V ≤ m.avg y) :
    p.reg pr wide sender (m.avg s) U V ≤
      m.avg (fun i => p.reg pr wide sender (s i) (x i) (y i)) := by
  unfold reg
  simp only [W3.avg_sub,W3.avg_add,W3.avg_mul,W3.avg_ite,W3.avg_const hm]
  refine sub_le_sub (sub_le_sub (add_le_add (add_le_add le_rfl ?_) le_rfl) le_rfl) le_rfl
  refine W3.max_le hm (W3.max_le hm (m.avg_const hm 0).ge (W3.cond hm _ ?_))
    (W3.max_le hm (W3.cond hm _ ?_) (W3.cond hm _ ?_))
  · rw [W3.avg_sub,W3.avg_const hm]
    exact sub_le_sub hu le_rfl
  · rw [W3.avg_sub,W3.avg_const hm]
    exact sub_le_sub hv le_rfl
  rw [W3.avg_mul']

theorem Pair.irreg_avg (hm : m.Good) (p : Pair) (pr wide sender : Bool) (s f : Three ℚ) :
    p.irreg pr wide sender (m.avg s) (m.avg f) ≤
      m.avg (fun i => p.irreg pr wide sender (s i) (f i)) := by
  by_cases hp : p.forced pr = true
  · simp only [irreg,hp,ite_true,W3.avg_sub,W3.avg_add,W3.avg_mul,W3.avg_ite,
      W3.avg_const hm,le_refl]
  simp only [irreg,hp,Bool.false_eq_true,ite_false]
  apply W3.max_le hm <;>
    simp only [W3.avg_sub,W3.avg_add,W3.avg_mul,W3.avg_ite,W3.avg_const hm,le_refl]

theorem Pair.cost_avg (hm : m.Good) (p : Pair) (pr wide sender : Bool) (s f : Three ℚ)
    (hu : U ≤ m.avg x) (hv : V ≤ m.avg y) :
    p.cost pr wide sender (m.avg s) (m.avg f) U V ≤
      m.avg (fun i => p.cost pr wide sender (s i) (f i) (x i) (y i)) := by
  unfold cost
  rw [W3.avg_sub,W3.avg_const hm]
  exact sub_le_sub (W3.max_le hm (p.reg_avg hm pr wide sender s hu hv)
    (p.irreg_avg hm pr wide sender s f)) le_rfl

theorem pair_price (hm : m.Good) (pr wide sender : Bool) (s f : Three ℚ)
    {p : Pair} (hp : p ∈ pairs) {K J : Role} {A B : Plan}
    (ha : Permits K A) (hb : Permits J B) :
    p.cost pr wide sender (m.avg s) (m.avg f)
      (peakR (m.avg s) pr wide p.half A) (peakS (m.avg s) wide B) ≤
      m.avg (fun i => pairMax (s i) (f i) pr wide sender) := by
  have u : peakR (m.avg s) pr wide p.half A ≤
      m.avg (fun i => upper full (peakR (s i) pr wide p.half)) :=
    (peakR_price hm s pr wide p.half A).trans_le (m.avg_mono hm fun i => ha.peakR_le _ _ _ _)
  have v : peakS (m.avg s) wide B ≤ m.avg (fun i => upper full (peakS (s i) wide)) :=
    (peakS_price hm s wide B).trans (m.avg_mono hm fun i => hb.peakS_le _ _)
  exact (p.cost_avg hm pr wide sender s f u v).trans (m.avg_mono hm fun i =>
    pairCost_max hp (s i) (f i) pr wide sender)

end R65.Rate
