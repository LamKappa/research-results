import RP.SF167.StampCuts
/-! Refund plan on the fixed clock, independent of every query and slot. -/
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

structure Plan (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (x : Occ V E → Mask D → ℚ) : Prop where
  nn : ∀ b ∈ book g T, ∀ j, 0 ≤ x b j
  top : ∀ b ∈ book g T, ∀ j, x b j ≤ b.1.len
  direct : ∀ b ∈ book g T, ∀ j, 0 < x b j →
    j ∈ g.labels P h ∧ ∃ e ∈ g.crossingSet F (Net.tag b.2), s e = j
  quiet : ∀ b ∈ allSingle g F T, ∀ j, x b j = 0
  pairs : ∀ j, ∀ b ∈ allPairs g P F T j, ∀ L, (∑ i ∈ L, x b i) ≤ b.1.len
  third : ∀ b ∈ allMixed g P F T, b ∉ allPairs g P F T (word g b.2) →
    ∀ j, x b j ≤ 2*b.1.len/3
  compatible : ∀ j, ∀ b ∈ allPairs g P F T j, Pricing.priority g P h j = true →
    ∀ z : Mask D, ∀ d, j d ≠ 0 → z d ≠ 0 → (∃ b ∈ book g T, 0 < x b z) →
      ∃ e ∈ g.crossingSet F (Net.tag b.2), s e = z
  scale : ∀ z, (∃ b ∈ book g T, 0 < x b z) →
    ∃ d, ε*g.death P h d ≤ g.publicTime P h z ∧
      ∀ b ∈ book g T, 0 < x b z → word g b.2 d ≠ 0

namespace Plan
variable {key l r₀ : Mask D → D} {x : Occ V E → Mask D → ℚ}
    {lead : Finset V → Mask D} {m : Occ V E → ℚ}
    {a₁ a₂ : Mask D → Mask D} {b : Occ V E}
    (a : Plan g P F h T s x)
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hk : Latest g P h key)
    (q₀ : g.GeneralRows P F s recordOf (book g T) (allSingle g F T) (allMixed g P F T)
      (g.cutEdges F recordOf) m lead (allPairs g P F T) a₁ a₂)

include q₀ in
theorem label_choice (hb : b ∈ allPairs g P F T j)
    (hv : ∃ e ∈ g.crossingSet F (Net.tag b.2),s e = i) : i=a₁ j ∨ i=a₂ j := by
  have hn : a₁ j ≠ a₂ j := by
    intro he
    apply q₀.present ⟨b,hb⟩
    rw [←q₀.split _ ⟨b,hb⟩,he,Binary.twice]
  obtain ⟨e,he,rfl⟩ := hv
  obtain ⟨_,p,q,hpq⟩ := mem_filter.mp (mem_filter.mp hb).1
  exact hpq.other hn (q₀.side j b hb _ (by simp)) (q₀.side j b hb _ (by simp))
    (mem_filter.mp he).1 (mem_filter.mp he).2

include a hc hh hk q₀ in
theorem terms : g.Receipts P F s recordOf (book g T) (allSingle g F T) (allMixed g P F T)
    (g.cutEdges F recordOf) (allPairs g P F T) a₁ a₂ h key x := by
  refine ⟨a.nn,a.top,?_,a.quiet,?_,a.third,?_⟩
  · intro b hb j hpos
    obtain ⟨hj,e,he,hv⟩ := a.direct b hb j hpos
    exact ⟨hj,e,(mem_filter.mp he).1,(mem_filter.mp he).2,hv⟩
  · intro j b hb
    refine ⟨(pair_to_mixed hb).1,?_,a.pairs _ _ hb,fun i hi =>
      label_choice q₀ hb (a.direct _ (mem_filter.mp (q₀.hit _ hb)).1 _ hi).2⟩
    intro z hz
    obtain ⟨e,he,hz,hj⟩ := q₀.side j b hb z hz
    exact ⟨_,mem_filter.mpr ⟨he,hj⟩,hz⟩
  intro j hj hrate b hb z hz he
  obtain ⟨d,hd⟩ := id hj
  have ht : j ∈ reserveSet (book g T) (allMixed g P F T) (g.word recordOf)
      (Net.duration recordOf) (fun _ => 4/3) key (allPairs g P F T) {j} :=
    mem_filter.mpr ⟨mem_singleton_self _,hrate⟩
  have htl := winning_fraction (y:=Net.duration recordOf) q₀.st (fun b _ => (recordOf b).pos.le) (fun _ _ => by norm_num)
    q₀.hit (fun v hv => (hk v (q₀.present hv)).1) ht
  rw [read_names hc hh,←(hk j (q₀.present ⟨d,hd⟩)).2] at htl
  have hpr : Pricing.priority g P h j = true := by
    rw [Pricing.priority,decide_eq_true_eq,← read_time hc j]
    exact lt_of_mul_lt_mul_left htl (by norm_num)
  exact label_choice q₀ hd
    (a.compatible j d hd hpr z (key j) (hk j (q₀.present ⟨d,hd⟩)).1 he ⟨b,hb,hz⟩)

include a hc hh in
theorem scaled (z : Mask D) :
    0 ≤ ∑ b ∈ book g T, x b z ∧ (∑ b ∈ book g T, x b z) ≤
        2/ε*g.publicTime P h z := by
  refine ⟨sum_nonneg (fun b hb => a.nn b hb z),?_⟩
  by_cases he : ∃ b ∈ book g T, 0 < x b z
  · obtain ⟨d,hd,hs⟩ := a.scale _ he
    have ht : (∑ b ∈ book g T,x b z) ≤
        timeOn (book g T) (g.word recordOf) (Net.duration recordOf) d := by
      unfold timeOn
      rw [sum_filter]
      apply sum_le_sum
      intro b hb
      split
      · exact a.top b hb z
      next hn => exact le_of_not_gt fun h => hn (hs b hb h)
    rw [read_names hc hh] at ht
    refine ht.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ eps_pos]
    linarith only [hd]
  exact le_trans (sum_nonpos (fun b hb => le_of_not_gt fun h => he ⟨b,hb,h⟩))
    (mul_nonneg (div_nonneg (by norm_num) eps_pos.le) (g.public_nn ..))

end Plan
end
end R67.Era
