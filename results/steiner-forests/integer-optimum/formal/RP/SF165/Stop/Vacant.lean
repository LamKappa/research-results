import RP.SF165.Stop.Twin

/-! One backwards step of the double-cut inequality. The reserve equals
the clipped real peak of the cell of x. Opening a vacant cell spends
that reserve. Lifting through the vacancy then earns a full increment. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

variable {L : Finset V} {D : Finset I}

theorem Twin.opening (h : Twin s E (live A p) x) (hn : Nested s E)
    (hr : R ⊆ E) (ht : 0 ≤ t) (hb : t ≤ b)
    (hp : ∀ v ∈ A, v ≠ r → p v ≤ b) (hw : ∀ i ∈ E, 0 ≤ w i) :
    ∃ T ⊆ E, (∀ v ∈ live A p, ¬Same s T v x) ∧
      gain s A (dropAll p t) w R - extra s A x (dropAll p t) (b-t) R ≤
        gain s A (dropAll p t) w T := by
  obtain ⟨e,he,f,hf,hx,hf',hpair,hU⟩ := h
  let T := insert f (insert e R)
  have hT : T ⊆ E := insert_subset hf (insert_subset he hr)
  have heT : e ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have hfT : f ∈ T := mem_insert_self _ _
  refine ⟨T,hT,?_,?_⟩
  · intro v hv hm
    exact hf' ((hm _ hfT).mp ((hpair _ hv).mp ((hm _ heT).mpr hx)))
  obtain ⟨B,hB,ha,hc⟩ := chosen s T A (dropAll p t)
  have hsub : live A (dropAll p t) ⊆ live A p := by
    intro v hv
    obtain ⟨hm,hv'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hm,ht.trans_lt (sub_pos.mp hv')⟩
  have hap : Apart s (insert e R) B := by
    intro u hu v hv hu'
    apply ha _ hu _ hv
    exact hu'.insert ((hpair _ (hsub (hB hu))).symm.trans
      ((hu' e (mem_insert_self _ _)).trans (hpair _ (hsub (hB hv)))))
  have hle := split_price hn hr he hx (fun _ hi h' _ hv => hU _ hi h' _ (hsub hv))
    (sub_nonneg.mpr hb) (r:=r) (fun _ hv hne => sub_le_sub (hp _ hv hne) le_rfl)
    hB hap
  have hwe : (∑ i ∈ R, w i) ≤ ∑ i ∈ T, w i :=
    sum_le_sum_of_subset_of_nonneg ((subset_insert e R).trans (subset_insert _ _))
      (fun _ hi _ => hw _ (hT hi))
  unfold gain
  linarith only [hle,hwe,hc]

def net (s : I → Finset V) (A : Finset V) (x : V)
    (p : V → ℚ) (b : ℚ) (w : I → ℚ) (R : Finset I) :=
  gain s A p w R - extra s A x p b R

theorem vacancy_step (hn : Nested s E) (hr : R ⊆ E)
    (hD : Traces s E D L) (hx : x ∈ L) (hl : live A p ⊆ L)
    (ht : 0 ≤ t) (hb : t ≤ b) (hm : b ≤ peak p A)
    (hp : ∀ v ∈ A, v ≠ r → p v ≤ b)
    (hw : ∀ i ∈ E, 0 ≤ cutPrice w t D i) :
    ∃ T ⊆ E, net s A x (dropAll p t) (b-t) (cutPrice w t D) R +
      (if Twin s E (live A p) x then t else -t) ≤ net s A x p b w T := by
  by_cases h : Twin s E (live A p) x
  · rw [ite_eq_left h]
    obtain ⟨H,hH,hem,hh⟩ := h.opening hn hr ht hb hp hw
    obtain ⟨T,hT⟩ := saturate hn hD hH
    refine ⟨T,hT.small,?_⟩
    have h0 := vacant_gain hT hl ht (hb.trans hm) hw hx hem
    have he : extra s A x p b T = 0 := extra_zero
      (fun v hv h' => hem _ hv (h'.sub hT.sub)) (ht.trans hb)
    rw [net,net,he,sub_zero]
    exact (add_le_add hh le_rfl).trans h0
  rw [ite_eq_right h]
  obtain ⟨T,hT⟩ := saturate hn hD hr
  refine ⟨T,hT.small,?_⟩
  have h0 := slide_gain hT hl ht (hb.trans hm) hw
  have h1 := extra_limit hT.sub ht s A x p b
  unfold net
  linarith only [h0,h1]

end
end R65.Stop.Cut
