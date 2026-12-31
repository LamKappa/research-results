import RP.SF165.Stop.Lift

/-! A raised one-child vacancy has two distinct incident splits which
agree on the real live prizes. Adding both can split just the cell of x
into at most two occupied real pieces. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {a b t u : ℚ}

def Twin (s : I → Finset V) (E : Finset I) (P : Finset V) (x : V) : Prop :=
  ∃ e ∈ E, ∃ f ∈ E, x ∈ s e ∧ x ∉ s f ∧
    (∀ v ∈ P, v ∈ s e ↔ v ∈ s f) ∧
    ∀ i ∈ E, x ∈ s i → ∀ v ∈ P, v ∈ s e → v ∈ s i

def extra (s : I → Finset V) (A : Finset V) (x : V)
    (p : V → ℚ) (b : ℚ) (R : Finset I) :=
  min b (peak p (cell s R A x))

omit [DecidableEq V] [DecidableEq I] in
theorem extra_nn (s : I → Finset V) (A : Finset V) (x : V) (p : V → ℚ)
    (hb : 0 ≤ b) (R : Finset I) : 0 ≤ extra s A x p b R :=
  le_min hb (peak_nn ..)

omit [DecidableEq V] [DecidableEq I] in
theorem extra_zero (hem : ∀ v ∈ live A p, ¬Same s R v x) (hb : 0 ≤ b) :
    extra s A x p b R = 0 := by
  apply le_antisymm _ (extra_nn _ _ _ _ hb _)
  apply (min_le_right _ _).trans
  refine peak_le le_rfl fun _ hv => le_of_not_gt (fun hp =>
    hem _ (mem_filter.mpr ⟨(mem_filter.mp hv).1,hp⟩) (mem_filter.mp hv).2)

omit [DecidableEq V] [DecidableEq I] in
theorem extra_limit (hr : R ⊆ T) (ht : 0 ≤ t)
    (s : I → Finset V) (A : Finset V) (x : V) (p : V → ℚ) (b : ℚ) :
    extra s A x p b T ≤ extra s A x (dropAll p t) (b-t) R + t := by
  rw [extra,extra,← sub_le_iff_le_add,← min_sub_sub_right]
  apply min_le_min le_rfl
  rw [shift_peak ht]
  exact (sub_le_sub (peak_le (peak_nn _ _) fun _ hv =>
    le_peak _ (finer hr _ _ _ hv)) le_rfl).trans (le_max_right _ _)

omit [DecidableEq V] [DecidableEq I] in
theorem Twin.sub {P : Finset V} (h : Twin s E P x) (hs : B ⊆ P) :
    Twin s E B x := by
  obtain ⟨u,hu,v,hv,ha,hb,hc,hd⟩ := h
  exact ⟨u,hu,v,hv,ha,hb,fun _ hz => hc _ (hs hz),
    fun _ hi hx _ hz => hd _ hi hx _ (hs hz)⟩

omit [DecidableEq V] [DecidableEq I] in
theorem middle (hn : Nested s E) (hr : R ⊆ E) (he : e ∈ E)
    (hxe : x ∈ s e) (hu : ∀ i ∈ E, x ∈ s i → ∀ y ∈ A, y ∈ s e → y ∈ s i)
    (hy : y ∈ A) (hz : z ∈ A) (hyz : Same s R y z)
    (hd : ¬(y ∈ s e ↔ z ∈ s e)) : Same s R y x := by
  intro j hj
  have hyz' := hyz j hj
  constructor
  · intro h
    rcases hn e he j (hr hj) with h₁|h₁|h₁
    · exact h₁ hxe
    · exact (hd (iff_of_true (h₁ h) (h₁ (hyz'.mp h)))).elim
    exact (hd (iff_of_false (disjoint_right.mp h₁ h)
      (disjoint_right.mp h₁ (hyz'.mp h)))).elim
  intro h
  by_cases he' : y ∈ s e
  · exact hu j (hr hj) h _ hy he'
  exact hyz'.mpr (hu j (hr hj) h _ hz (by by_contra h0;exact hd (iff_of_false he' h0)))

theorem split_price (hn : Nested s E) (hr : R ⊆ E) (he : e ∈ E)
    (hxe : x ∈ s e)
    (hu : ∀ i ∈ E, x ∈ s i → ∀ y ∈ live A p, y ∈ s e → y ∈ s i)
    (hb : 0 ≤ b) (hp : ∀ v ∈ A, v ≠ r → p v ≤ b)
    (ha : B ⊆ live A p) (hy : Apart s (insert e R) B) :
    (∑ v ∈ B, p v) ≤ price s R A p + extra s A x p b R := by
  have hB := ha.trans (live_sub A p)
  by_cases hd : Apart s R B
  · exact (lower hB hd p).trans (le_add_of_nonneg_right (extra_nn _ _ _ _ hb _))
  unfold Apart at hd
  push Not at hd
  obtain ⟨u,h₁,v,h₂,huv,hne⟩ := hd
  have diff : ¬(u ∈ s e ↔ v ∈ s e) := fun h => hne (hy _ h₁ _ h₂ (huv.insert h))
  have hx := middle hn hr he hxe hu (ha h₁) (ha h₂) huv diff
  obtain ⟨w,hw,h3,hwx⟩ : ∃ w ∈ B, Apart s R (B.erase w) ∧ Same s R w x ∧ w ≠ r := by
    by_cases hu' : u = r
    · exact ⟨v,h₂,remove_one hn hr he hy h₂ h₁ huv.symm hne.symm,huv.symm.trans hx,
        fun heq => hne (hu'.trans heq.symm)⟩
    exact ⟨u,h₁,remove_one hn hr he hy h₁ h₂ huv hne,hx,hu'⟩
  have hh := lower ((erase_subset w B).trans hB) h3 p
  have hl : p w ≤ extra s A x p b R := le_min (hp w (hB hw) hwx.2)
    (le_peak _ (mem_filter.mpr ⟨hB hw,hwx.1⟩))
  rw [← sum_erase_add _ _ hw]
  exact add_le_add hh hl

end
end R65.Stop.Cut
