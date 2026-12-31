import RP.SF165.Ledger.Scale
import RP.SF165.Ledger.FixedPay

namespace R65.Rebate
open R67 R67.Era Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D} {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)

theorem scaling {v t : ℚ} (hv : 0 ≤ v) (ht : Sale.tiny*t ≤ v) :
    2*t + 2*Supply.Grades.mStar*v ≤ (Sale.refundCap-1)*v := by
  have h₀ : 2*t ≤ 2/Sale.tiny*v := by
    rw [div_mul_eq_mul_div,le_div_iff₀ Sale.tiny_pos]
    linarith only [ht]
  rw [Sale.ref_eq]
  have h₁ := mul_nonneg (show 0 ≤ 2/Cfg.ε from div_nonneg (by norm_num) Cfg.ε_pos.le) hv
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℚ) Supply.Grades.mStar) hv
  linarith only [h₀,h₁,h₂,hv]

include hc hh hf hs in
theorem capacity (i : Mask D) :
    (∑ b ∈ book g T,extra g P F h T s b i) ≤
      (Sale.refundCap-1)*g.publicTime P h i := by
  by_cases hx : ∃ b ∈ book g T, Receives g P F h T s b i
  · obtain ⟨b,_,_,J,hJ,hx⟩ := hx
    obtain ⟨ho,_⟩ := private_row hc hJ hx
    obtain ⟨d,hd⟩ := last_named (last hc hJ)
    have hw : Sale.tiny * age g P F T J ≤ g.publicTime P h i := by
      rcases private_source hx with rfl|hx
      · exact (mul_le_mul_of_nonneg_right tiny_le
          (show 0 ≤ age g P F T J from sum_nonneg fun r _ => r.pos.le)).trans hJ.2
      · exact hx.2.2.2.2
    have hsum : (∑ b ∈ book g T,extra g P F h T s b i) ≤
        timeOn (book g T) (g.word recordOf) (Net.duration recordOf) d +
        ∑ b ∈ book g T with extraSource g P F h T J i b,b.1.len := by
      rw [timeOn,sum_filter,sum_filter,←sum_add_distrib]
      apply sum_le_sum
      intro b hb
      change _ ≤ (if word g b.2 d ≠ 0 then b.1.len else 0) +
        if extraSource g P F h T J i b then b.1.len else 0
      have hl := (bounds g P F h T s b i).2
      have hp := b.1.pos
      by_cases hu : word g b.2 d ≠ 0
      · rw [ite_eq_left hu]
        split <;> linarith
      rw [ite_eq_right hu,zero_add]
      split
      · exact hl
      next hn =>
        exact le_of_not_gt fun e => hn ((name_or_direct hc hf hs hb (pay_iff.mp e) ho hd).resolve_left hu)
    rw [read_names hc hh,Net.death,use_name hc hh,(last_iff.mp hd).2] at hsum
    exact hsum.trans ((add_le_add le_rfl (outside hc hh hJ i)).trans
      (scaling (g.public_nn ..) hw))
  · apply le_trans (sum_nonpos fun b hb => le_of_not_gt fun ht => hx ⟨b,hb,pay_iff.mp ht⟩)
    exact mul_nonneg (by linarith only [Sale.ref_min]) (g.public_nn ..)

include hc hh hf hs in
theorem fixed : Ledger.Fixed g P F h T s (extra g P F h T s) := by
  refine ⟨fun b _ i => (bounds _ _ _ _ _ _ _ _).1,fun b _ i => (bounds _ _ _ _ _ _ _ _).2,
    ?_,?_,fun _ _ hb L => split_budget hb L,?_,?_,capacity hc hh hf hs⟩
  · intro b _ i hx
    obtain ⟨he,J,hJ,hb⟩ := pay_iff.mp hx
    exact ⟨(private_row hc hJ hb).2,he⟩
  · intro b hb i
    refine le_antisymm (le_of_not_gt ?_) (bounds _ _ _ _ _ _ _ _).1
    intro hp
    obtain ⟨_,_,_,h₁|h₂⟩ := pay_iff.mp hp
    · rcases h₁.1 with hm|h₃
      · exact disjoint_left.mp g.never_both hb hm
      have hw : g.width F (Net.tag b.2) = 1 := Net.onlyOne_iff.mp (mem_filter.mp hb).2
      exact (by decide : (1:ℕ)≠3) (hw.symm.trans h₃.2.1)
    have hw : g.width F (Net.tag b.2) = 1 := Net.onlyOne_iff.mp (mem_filter.mp hb).2
    exact (by decide : (1:ℕ) ≠ 2) (hw.symm.trans h₂.1)
  · intro b hb hn i
    rw [extra,cut,ite_eq_left hb,ite_eq_right hn]
    split
    · exact le_of_eq (by ring)
    exact div_nonneg (mul_nonneg (by norm_num) b.1.pos.le) (by norm_num)
  · rintro j b hb hp i d hj hd ⟨u,_,hx⟩
    exact consistent hc hh hf hs hb hp hj hd (pay_iff.mp hx)

include hc hh hf hs in
theorem usable [Nonempty D] (hp : (g.labels P h).Nonempty) :
    ∃ key,Latest g P h key ∧
    let w := cash g P F T key (extra g P F h T s)
    (∀ i,0 ≤ w i ∧ w i ≤ Sale.refundCap*g.publicTime P h i) ∧
    Pricing.removal g P F w := by
  obtain ⟨key,hk⟩ := latest hc hh
  exact ⟨key,hk,(fixed hc hh hf hs).all hc hh hk hp hf hs⟩

end
end R65.Rebate
