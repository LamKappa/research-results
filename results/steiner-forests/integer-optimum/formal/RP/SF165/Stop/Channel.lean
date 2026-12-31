import RP.SF165.Stop.Lifted

/-! The rebate on a split channel uses actual deleted IDs. Intermediate
components may require new peaks. All of them are paid for, simultaneously,
by the clipped charges in the lift. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

namespace Scan
variable {a : Scan V I} {n m : ℕ}

structure PathCut (s : I → Finset V) (E : Finset I) (A : Finset V)
    (q : V → ℚ) (w : I → ℚ) (x y : V) (b : ℚ) (T : Finset I) : Prop where
  sub : T ⊆ E
  nonempty : T.Nonempty
  splits : ∀ i ∈ T, ¬(x ∈ s i ↔ y ∈ s i)
  covers : ∀ v ∈ A, b ≤ q v → Same s T v x ∨ Same s T v y
  pays : ∀ B ⊆ A, Apart s T B → (∀ v ∈ B, ¬Same s T v x) →
    (∀ v ∈ B, ¬Same s T v y) → b + (∑ v ∈ B, q v) ≤ ∑ i ∈ T, w i

omit [DecidableEq I] [DecidableEq V] in
theorem PathCut.apart (h : PathCut s E A q w x y b T) : ¬Same s T x y := by
  obtain ⟨i,hi⟩ := h.nonempty
  exact fun he => h.splits _ hi (he _ hi)

theorem channel_at (h : a.Sound) (he : e ∈ a.cuts n)
    (hx : x ∈ a.shown n) (hy : y ∈ a.shown n)
    (hne : ¬(x ∈ a.side e ↔ y ∈ a.side e)) :
    ∃ T, a.Lifted n {e} T ∧ PathCut a.side a.edges a.names a.q a.w x y
      (a.mesh.time (n+1)) T := by
  obtain ⟨T,hT⟩ := lifted h n (singleton_subset_iff.mpr he)
  have he' : e ∈ T := hT.sub (mem_singleton_self _)
  have hxy : ¬Same a.side T x y := fun hxy => hne (hxy _ he')
  refine ⟨T,hT,hT.legal,⟨e,he'⟩,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,hc⟩ := hT.copies _ hi
    obtain rfl := mem_singleton.mp hj
    exact fun hv => hne ((hc _ hx).symm.trans (hv.trans (hc _ hy)))
  · intro v hv hq
    exact split_or hne (shown_iff.mpr ⟨hv,(a.mesh.rising (Nat.lt_succ_self n)).trans_le hq⟩)
      hx hy hT.copies
  intro B hb ha hbx hby
  have low (v : V) (hv : v ∈ B) : a.q v ≤ a.mesh.time n := by
    by_contra! hu
    exact (split_or hne (shown_iff.mpr ⟨hb hv,hu⟩) hx hy hT.copies).elim (hbx v hv) (hby v hv)
  have h'x : x ∉ B := fun hu => hbx _ hu (Same.refl _ _ _)
  have h'y : y ∉ insert x B := by
    intro hu
    rcases mem_insert.mp hu with eq|hu'
    · exact hxy (eq.symm ▸ (Same.refl a.side T x))
    exact hby _ hu' (Same.refl _ _ _)
  have ha' : Apart a.side T (insert y (insert x B)) := by
    intro u hu v hv huv
    simp only [mem_insert] at hu hv
    rcases hu with rfl|rfl|hu₀ <;> rcases hv with rfl|rfl|hv₀
    · rfl
    · exact False.elim (hxy huv.symm)
    · exact False.elim (hby _ hv₀ huv.symm)
    · exact False.elim (hxy huv)
    · rfl
    · exact False.elim (hbx _ hv₀ huv.symm)
    · exact False.elim (hby _ hu₀ huv)
    · exact False.elim (hbx _ hu₀ huv)
    exact ha _ hu₀ _ hv₀ huv
  have hm := hT.pays _ (insert_subset (shown_iff.mp hy).1
    (insert_subset (shown_iff.mp hx).1 hb)) ha'
  rw [sum_insert h'y,sum_insert h'x,min_eq_left (shown_iff.mp hy).2.le,
    min_eq_left (shown_iff.mp hx).2.le,sum_congr (s₁:=B) rfl
      (fun v hv => min_eq_right (low v hv)),sum_singleton] at hm
  have hu : a.mesh.step ≤ a.residual n e :=
    Mesh.clearance (residual_grid h n (mem_filter.mp he).1) (mem_filter.mp he).2
  rw [a.mesh.next]
  linarith only [hu,hm]

theorem channel (h : a.Sound) (hx : x ∈ a.shown n) (hy : y ∈ a.shown n)
    (hd : ¬Same a.side (a.cuts n) x y) :
    ∃ T, PathCut a.side a.edges a.names a.q a.w x y (a.mesh.time (n+1)) T := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ a.cuts n, ¬(x ∈ a.side i ↔ y ∈ a.side i) := by
    by_contra hn
    exact hd fun i hi => by by_contra he;exact hn ⟨i,hi,he⟩
  obtain ⟨T,_,ht⟩ := channel_at h hi hx hy he
  exact ⟨T,ht⟩

end Scan

end
end R65.Stop.Cut
