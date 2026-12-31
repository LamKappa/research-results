import DD.Core
/-! The actual optimal connection prices for (2), including the form in
the survival variable p. Unlike a bound on one binary comparison, this
statement also compares the sum with any feasible physical support.
The graph may consist just of the edge IDs of a comparison tree. -/
namespace DD
open KSum Physical Normalize Clock Finset Filter Topology
noncomputable section

def Integrated (f : ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ P : ℝ → ℝ, Tendsto P (𝓝[>] 0) (𝓝 0) ∧ P 1 = z ∧
    ∀ p, 0 < p → p ≤ 1 → HasDerivAt P (f p / p) p

theorem converted {f : ℝ → ℝ} {z : ℝ} (h : Tail 0 f z) :
    Integrated (fun p => f (-Real.log p)) z := by
  obtain ⟨T,d,v,u⟩ := h
  refine ⟨fun p => T (-Real.log p),?_,by simpa using v,?_⟩
  · exact u.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  intro p hp _
  have pt := (d (-Real.log p)).comp p (Real.hasDerivAt_log hp.ne').neg
  rw [neg_mul_neg,←div_eq_mul_inv] at pt
  exact pt

variable {V E I : Type} [DecidableEq V] [DecidableEq E]
  {G : Network V E} {c : E → ℝ} {J : Finset I} {body : I → Finset V} {x : I → ℝ}
  {r : V} {B : Finset V} {F : Finset E}

theorem optimal_charge [Fintype E] (hc : ∀ e, 0 ≤ c e)
    (rates : Twig.Rates J body x B) (sp : spans G F (insert r B)) :
    ∃ (buy : Finset V → Finset E) (v : ℝ),
      (∀ A ⊆ B, BestBuy G r c B A (buy A)) ∧
      v ≤ beta * bill c F ∧
      Tail 0 (fun t => avg J body x t B (fun A => bill c (buy A))) v ∧
      Integrated (fun p => avg J body x (-Real.log p) B (fun A => bill c (buy A))) v := by
  classical
  have possible (A : Finset V) : ∃ H, A ⊆ B → BestBuy G r c B A H := by
    by_cases m : A ⊆ B
    · obtain ⟨H,h⟩ := buy_exists sp m c
      exact ⟨H,fun _ => h⟩
    · exact ⟨∅,fun h => (m h).elim⟩
  choose buy ok using possible
  let fee := fun A => bill c (buy A)
  have z : fee ∅ = 0 :=
    le_antisymm (by simpa [bill,fee] using (ok ∅ (empty_subset _)).2 ∅ (by simp [Serves])) (bill_nn hc _)
  have tail := integration rates.toCover (Subset.refl _) z
  refine ⟨buy,_,ok,?_,tail,converted tail⟩
  by_cases ne : B.Nonempty
  · obtain ⟨t,w,ht,hw,s,q,le,nd,e⟩ := normalize hc ne sp
    have big : t.cost+w < t.cost+w+1 := lt_add_one _
    have comp := treeComparison J body x t w _ nd ht hw big (by rw [e];exact rates)
    rw [e] at comp
    refine le_trans ?_ (comp.trans (mul_le_mul_of_nonneg_left le beta_pos.le))
    refine value_mono rates.toCover (Subset.refl _) z
      (Twig.ask_empty ((add_nonneg (Twig.cost_nonneg ht) hw).trans big.le) ht hw) ?_
    intro A sub
    obtain ⟨Q,hq,v⟩ := routed_price hc ht hw q s big (e.symm ▸ sub)
    rw [e] at hq
    exact ((ok A sub).2 Q hq).trans v
  rw [not_nonempty_iff_eq_empty.mp ne,value_empty]
  exact mul_nonneg beta_pos.le (bill_nn hc _)
end
end DD
