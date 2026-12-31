import RP.SF165.Rate.Shape

/-! The minimum price of the leaf is used only in the structural receipts,
where its substitution is conservative. The proof works for all full convex
mixtures of menu vertices. -/
namespace R65.Rate
open Cfg

variable {t : Role} {P : Plan} {h s f q : ℚ}

theorem Permits.rates (hp : Permits t P) :
    0 ≤ P.z ∧ 0 ≤ P.rho ∧ 6*P.rho ≤ P.ell ∧ P.rho ≤ P.far ∧
    2*P.far ≤ P.z ∧ 0 ≤ P.g2 ∧ doc ≤ P.half := by
  obtain ⟨_,_,_,_,hz,_,_,_,_,_,_,_,hr,hg,_,_,_,_,_,_,_,hh,_,_,_,he,hf,hu,_⟩ := hp.shape
  exact ⟨hz,hr,he,hf,hu,hg,hh⟩

theorem Permits.floors (hp : Permits t P) (hh : 0 ≤ h) :
    P.rho ≤ ds h P ∧ P.rho ≤ psi h P := by
  obtain ⟨hz,_,he,hf,hu,_⟩ := hp.rates
  have a := mul_nonneg hh hz
  have b := mul_nonneg (mul_nonneg (show 0 ≤ portion by decide +kernel) hh) hz
  exact ⟨le_min (by linarith only [hf,hu]) (by linarith only [he,a]),
    le_min hf (by linarith only [he,b])⟩

theorem Permits.A_order (hp : Permits t P) (hh : 0 ≤ h) (sc : Bool) :
    P.half/2 ≤ A1 h sc P ∧ A1 h sc P ≤ A2 sc P ∧ target P ≤ A2 sc P := by
  obtain ⟨hz,_,he,hf,hu,hg,ha⟩ := hp.rates
  have h₀ : P.half/2 ≤ target P := by
    unfold target
    unfold Plan.half at ha ⊢
    linarith only [ha,show 0 ≤ doc by decide +kernel]
  have h₁ := mul_nonneg hh hz
  have h₂ := mul_nonneg h₁ (show 0 ≤ 2-portion by decide +kernel)
  have ht : target P ≤ A2 sc P := by
    have hle : target P ≤ target P+2*P.g2 := by linarith only [hg]
    cases sc
    · exact (hle.trans (le_max_right _ _)).trans (le_max_left _ _)
    exact hle.trans (le_max_right _ _)
  have hm : max (target P-P.g1) (target P+2*P.g2) ≤ A2 sc P := by
    cases sc
    · exact le_max_left _ _
    exact le_rfl
  have h₃ := (le_max_left _ _).trans hm
  have h₄ := (le_max_right _ _).trans hm
  refine ⟨?_,?_,ht⟩
  · cases sc
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    exact (le_max_left _ _).trans (le_max_left _ _)
  unfold A1
  split
  next =>
    refine max_le (max_le (h₀.trans ht) ?_) (max_le ?_ ?_) <;>
      linarith only [he,h₂,h₁,ht,h₃,h₄,hz]
  next hsc =>
    have ho : target P+2*P.g1 ≤ A2 sc P := by
      simp only [A2,hsc,Bool.false_eq_true,ite_false]
      exact le_max_right _ _
    refine max_le (max_le (max_le (h₀.trans ht) ?_) (max_le ?_ ?_)) (max_le ?_ ?_) <;>
      linarith only [he,h₂,h₁,ht,h₃,h₄,hz,ho,hf,hu,hg]

theorem Permits.BE_order (hp : Permits t P) (hh : 0 ≤ h) (sc : Bool) :
    B1 h sc P ≤ B2 sc P ∧ E1 h sc P ≤ E2 sc P := by
  have a := (hp.A_order hh sc).2.1
  have ds₀ := (hp.floors hh).1
  have b := hp.rates
  constructor
  · exact max_le_max a (by linarith only [ds₀])
  unfold E1 E2
  split
  · exact a
  exact max_le_max a (by linarith only [b.2.2.2.1,b.2.2.2.2.1])

theorem Permits.A_mono (hp : Permits t P) (hs : h ≤ s) (sc : Bool) :
    A1 s sc P ≤ A1 h sc P := by
  have hu := mul_le_mul_of_nonneg_right hs hp.rates.1
  have hv := mul_le_mul_of_nonneg_right hu (show 0 ≤ 2-portion by decide +kernel)
  unfold A1
  split
  · exact max_le_max (max_le_max le_rfl (by linarith only [hv]))
      (max_le_max (by linarith only [hu]) le_rfl)
  exact max_le_max (max_le_max (max_le_max le_rfl (by linarith only [hv]))
      (max_le_max (by linarith only [hu]) le_rfl)) le_rfl

theorem Permits.regular_mono (hp : Permits t P) (hs : h ≤ s) (last sc : Bool) (f q : ℚ) :
    regularDue s f q last sc P ≤ regularDue h f q last sc P := by
  have hu := mul_le_mul_of_nonneg_right hs hp.rates.1
  have hv := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ portion by decide +kernel)) hp.rates.1
  have hd : ds h P ≤ ds s P := min_le_min le_rfl (by linarith only [hu])
  have ht : psi h P ≤ psi s P := min_le_min le_rfl (by linarith only [hv])
  have hb : B1 s sc P ≤ B1 h sc P :=
    max_le_max (hp.A_mono hs sc) (by linarith only [hd])
  have he : E1 s sc P ≤ E1 h sc P := by
    unfold E1
    split
    · exact hp.A_mono hs sc
    exact max_le_max (hp.A_mono hs sc) le_rfl
  have hm := sub_nonneg.mpr (min_le_right q f)
  have ha := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb hm)
    (le_refl (min q f*B2 sc P))) (le_refl (P.lam*back f q))
  have hc := add_le_add (mul_le_mul_of_nonneg_left he hm) (le_refl (min q f*E2 sc P))
  unfold regularDue
  refine sub_le_sub (sub_le_sub ?_ le_rfl)
    (mul_le_mul_of_nonneg_left (sub_le_sub ht le_rfl) (le_max_left _ _))
  split
  · exact max_le_max (max_le_max ha hc) le_rfl
  exact max_le_max ha hc

theorem Permits.pure_mono (hp : Permits t P) (hs : h ≤ s) (k : Kind)
    (f q : ℚ) (last sc : Bool) :
    pureCost k s f s q last sc P ≤ pureCost k s f h q last sc P := by
  unfold pureCost
  refine add_le_add le_rfl (max_le_max le_rfl (add_le_add le_rfl ?_))
  split
  · exact le_rfl
  exact hp.regular_mono hs last sc f q

end R65.Rate
