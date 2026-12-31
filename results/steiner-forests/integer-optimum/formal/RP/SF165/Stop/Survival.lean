import RP.SF165.Stop.Scan

/-! Stability in the original prizes survives every raised-prize tick.
All nonzero residual edges still separate two true live points. -/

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

omit [DecidableEq V] [DecidableEq I] in
theorem peak_eq (h : a.Sound) : peak a.p a.names = a.p a.root :=
  le_antisymm (peak_le (h.prize _ h.head).1 (fun _ hx =>
    (h.prize _ hx).2.1.trans (h.prize _ hx).2.2)) (le_peak _ h.head)

omit [DecidableEq V] [DecidableEq I] in
theorem lead (h : a.Sound) (hx : x ∈ a.active n) : a.root ∈ a.active n := by
  obtain ⟨hm,hl⟩ := live_iff.mp hx
  exact live_iff.mpr ⟨h.head,hl.trans_le
    ((h.prize _ hm).2.1.trans (h.prize _ hm).2.2)⟩

omit [DecidableEq V] [DecidableEq I] in
theorem lead_budget (h : a.Sound) (hl : a.root ∈ a.active n) :
    a.mesh.step ≤ peak (a.real n) a.names := by
  have hh := (h.base_grid _ h.head).1
  exact (Mesh.clearance (hh.sub (a.mesh.aligned n))
    (sub_pos.mpr (live_iff.mp hl).2)).trans (le_peak _ h.head)

theorem both (h : Stable a.side (a.cuts n) a.names (a.real n) (a.residual n))
    (he : e ∈ a.cuts n) :
    (∃ x ∈ a.active n, x ∈ a.side e) ∧ (∃ y ∈ a.active n, y ∉ a.side e) := by
  have h₁ : peak (a.real n) a.names < price a.side {e} a.names (a.real n) := by
    have hh := h _ (singleton_subset_iff.mpr he)
    rw [gain,sum_singleton] at hh
    linarith only [hh,(mem_filter.mp he).2]
  obtain ⟨B,hb,ha,hc⟩ := chosen a.side {e} a.names (a.real n)
  have h₂ : ¬∀ x ∈ B, ∀ y ∈ B, (x ∈ a.side e ↔ y ∈ a.side e) := by
    intro hh
    have h₃ : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact ha _ hx _ hy fun i hi => (mem_singleton.mp hi).symm ▸ hh _ hx _ hy
    exact h₁.not_ge (hc.symm.trans_le (peak_one _ (hb.trans (live_sub _ _)) h₃))
  constructor
  · by_contra! hn
    exact h₂ fun _ hx _ hy => iff_of_false (hn _ (hb hx)) (hn _ (hb hy))
  by_contra! hn
  exact h₂ fun _ hx _ hy => iff_of_true (hn _ (hb hx)) (hn _ (hb hy))

theorem stable (h : a.Sound) (n : ℕ) :
    Stable a.side (a.cuts n) a.names (a.real n) (a.residual n) := by
  induction n with
  | zero =>
    have hr : a.real 0 = a.p := by
      funext x
      simp [real,dropAll]
    rw [hr]
    exact fun _ ht => h.original _ (ht.trans (live_sub _ _))
  | succ n ih =>
    intro R hr
    have hu := hr.trans (a.descending (Nat.le_succ n))
    rcases R.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact (no_gain ..).le
    obtain ⟨x,hx,_⟩ := (both ih (hu hi)).1
    obtain ⟨T,hT⟩ := saturate (h.nested.sub (live_sub _ _)) (a.traces n) hu
    have hw (i) (hi : i ∈ a.cuts n) :
        0 ≤ cutPrice (a.residual n) a.mesh.step (a.ticks n) i :=
      residual_nn h (n+1) ((live_sub _ _) hi)
    rw [real_next]
    exact (slide_gain hT (true_shown h n) a.mesh.step_pos.le
      (lead_budget h (lead h hx)) hw).trans (ih _ hT.small)

theorem in_play (h : a.Sound) (he : e ∈ a.cuts n) : a.root ∈ a.active n := by
  obtain ⟨x,hx,_⟩ := (both (stable h _) he).1
  exact lead h hx

theorem over (h : a.Sound) : a.cuts a.mesh.size = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  exact (live_iff.mp (in_play h hi)).2.not_ge (h.base_grid _ h.head).2

theorem cost_step (a : Scan V I) (n : ℕ) :
    (∑ i ∈ a.edges, a.residual n i) - (∑ i ∈ a.edges, a.residual (n+1) i) =
      a.mesh.step*(a.ticks n).card := by
  have ht : a.ticks n ⊆ a.edges := (a.traces n).sub.trans (live_sub _ _)
  have he := price_sum (a.residual n) a.mesh.step (a.ticks n) a.edges
  rw [inter_eq_right.mpr ht] at he
  rw [next,he,add_sub_cancel_left,mul_comm]

theorem total (h : a.Sound) :
    (∑ i ∈ a.edges, a.w i) = a.mesh.area (fun n => (a.ticks n).card) := by
  have he (n : ℕ) : ∑ j ∈ range n, a.mesh.step*(a.ticks j).card =
      (∑ i ∈ a.edges, a.w i) - (∑ i ∈ a.edges, a.residual n i) := by
    induction n with
    | zero => rw [range_zero,sum_empty];exact (sub_self _).symm
    | succ n ih => rw [sum_range_succ,← cost_step,ih];ring
  have h0 : ∑ i ∈ a.edges, a.residual a.mesh.size i = 0 := by
    rw [sum_surviving (fun _ he => residual_nn h _ he)]
    rw [show live a.edges (a.residual a.mesh.size) = ∅ from over h,sum_empty]
  rw [Mesh.area,Mesh.points,he,h0,sub_zero]

end Scan

end
end R65.Stop.Cut
