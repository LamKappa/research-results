import RP.SF165.Ledger.Classes
import RP.SF167.TimingErrors

/-! Reclassification of the known and early positions is performed on whole
signatures. In particular the count below uses a union of target signatures. -/
namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} [prec : Era.Season.Precision]

variable [DecidableEq D] {c : Season.Scene g P F h Y T} {L : Supply.ListOf D}
    {s₀ w : Mask D → ℚ} {A : Rate.Atlas}

namespace Role

omit [DecidableEq D] in
theorem early_unfunded (he : c.early i J) : ¬timely g P F T c.cap J i := by
  intro ht
  apply he.2
  refine ⟨?_,by rw [he.1,card_singleton]⟩
  intro K hk
  rw [he.1,mem_singleton] at hk
  exact hk.symm ▸ ht

omit [DecidableEq D] in
theorem early_time (he : c.early i J) :
    g.publicTime P h i ≤ 2*c.previous J :=
  c.early_size (by rw [he.1];exact mem_singleton_self _) (early_unfunded he)

omit [DecidableEq D] in
theorem from_smaller (hs : within i j) (hi : j ∈ g.labels P h) (he : c.early j J) :
    ∃ d,i d ≠ 0 ∧ j d ≠ 0 ∧ g.target P F d = J := by
  obtain ⟨d,hd⟩ := Net.activeD_nonempty c.history hi
  have hn := (mem_filter.mp hd).2
  have hj : g.target P F d ∈ owners g P F j := owner_iff.mpr ⟨d,hn,rfl⟩
  rw [he.1,mem_singleton] at hj
  exact ⟨d,(mem_filter.mp (hs.2 hd)).2,hn,hj⟩

omit [DecidableEq D] in
theorem til (c : Season.Scene g P F h Y T) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hd : word g U d ≠ 0) : r.finish ≤ g.death P h d := by
  rw [Net.death,use_name c.clock c.history]
  exact (wait_test c.clock hr).mp ((on_row hu).mp hd).1

omit [DecidableEq D] in
theorem bound_early_link (hi : j ∈ g.labels P h) (he : c.early j J)
    (hh : sizable g P h Cfg.δ i j) :
    J ∈ owners g P F i ∧ ∀ r ∈ T,∀ U ∈ g.active r.old,
      word g U = i → r.finish ≤ 2/Cfg.δ*c.previous J := by
  obtain ⟨d,hd,hj,h₁⟩ := from_smaller hh.1 hi he
  refine ⟨owner_iff.mpr ⟨_,hd,h₁⟩,?_⟩
  intro r hr U hu hx
  rw [← mul_div_right_comm]
  have ho : word g U d ≠ 0 := hx.symm ▸ hd
  apply le_trans ((til c hr hu ho).trans (Net.after_user hj))
  rw [le_div_iff₀ (show 0 < Cfg.δ by norm_num [Cfg.δ]),mul_comm]
  exact hh.2.trans (early_time he)

def earlyHits (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (J : Finset V) :=
  (g.labels P h).filter fun i => c.early i J ∧ incoming c L i

def badKnown (c : Season.Scene g P F h Y T) (J : Finset V) :=
  (g.labels P h).filter fun i => c.known i ∧ J ∈ owners g P F i ∧
    ∀ r ∈ T, ∀ U ∈ g.active r.old, word g U=i → r.finish ≤ 2/Cfg.δ*c.previous J

omit [DecidableEq D] in
theorem missed (c : Season.Scene g P F h Y T) (J : Finset V) :
    ∑ i ∈ badKnown c J,g.publicTime P h i ≤
      (4/Cfg.δ)*charge g P F T J (c.cap J) := by
  have hδ : 0 < Cfg.δ := by norm_num [Cfg.δ]
  have hn := c.previous_nn J
  have hv : 0 ≤ 2/Cfg.δ*c.previous J := mul_nonneg (by positivity) hn
  refine le_trans (funded_prefix c.clock hv (R:=c.pivot J) (filter_subset _ _) ?_ ?_) ?_
  · intro i hi
    exact c.pivots (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2.1
  · intro r hr U hu hU
    exact (mem_filter.mp hU).2.2.2 _ hr _ hu rfl
  rw [←c.previous_sum]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (c.basis J).length) (by norm_num)) hv)
  exact le_of_eq (by ring)

theorem extra_cases (hi : i ∈ g.labels P h) (he : extra c L i) :
    ∃ J,i ∈ badKnown c J ∪ earlyHits c L J := by
  rcases he with ⟨h₁,j,hj,⟨J,he⟩,hs⟩|⟨⟨J,hJ⟩,h₂⟩
  · exact ⟨J,mem_union_left _ (mem_filter.mpr ⟨hi,h₁.1,bound_early_link hj he hs⟩)⟩
  · exact ⟨J,mem_union_right _ (mem_filter.mpr ⟨hi,hJ,h₂⟩)⟩

end Role
end
end R65.Ledger
