import RP.SF165LP.Terms

/-! The same deterministic answer is bounded at every feasible rational point. -/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] {g : Net V E D} {a : R67.Front E D}
  {av : Finset E → ℚ} {es : List E} {q : Finset E → Offer E Sale.M}
  {P : Finset E} {x : E → ℚ}

-- Adapted from R65.Offer.upper. The bound on each child now follows
-- from the coordinatewise constraint in the LP.
omit [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E] in
theorem one_level {T : ℚ} (o : Offer E Sale.M) (t : Sale.Slot → ℚ) (n : ℕ) (v : ℚ)
    (ht : 0 ≤ T) (hs : v ≤ g.bill o.stop)
    (rule : g.bill o.stop + Cfg.weight*drift g o T t ≤ (Cfg.r-Cfg.ν)*T)
    (hu : ∀ j, t j ≤ T)
    (hc : ∀ j, v ≤ g.bill (o.take j) + (Cfg.r+slack Sale.M n)*t j) :
    v ≤ (Cfg.r+slack Sale.M (n+1))*T := by
  have hm := Sale.M_pos
  have le : (bins Sale.M : ℚ)*(v-Cfg.r*T-slack Sale.M n*T) ≤ drift g o T t := by
    rw [← slotSum hm,sum_mul]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (unit_nn Sale.M)
    linarith only [hc j,mul_le_mul_of_nonneg_left (hu j) (slack_nn Sale.M n)]
  have hdebit : Cfg.weight * (bins Sale.M:ℚ)*(slack Sale.M n-slack Sale.M (n+1)) ≤ Cfg.ν := by
    calc
      _ ≤ Cfg.weight * (bins Sale.M:ℚ)*debit Sale.M :=
        mul_le_mul_of_nonneg_left (next_slack Sale.M n)
          (mul_nonneg Cfg.weight_pos.le (bins_pos hm).le)
      _ ≤ (1+Cfg.p*(bins Sale.M:ℚ))*debit Sale.M := by
        have hw : Cfg.weight ≤ Cfg.p := by norm_num [Cfg.weight,Cfg.μ,Cfg.p]
        apply mul_le_mul_of_nonneg_right _ (debit_pos Sale.M).le
        linarith only [mul_le_mul_of_nonneg_right hw (bins_pos hm).le]
      _ = Cfg.ν := debit_mul Sale.M
  have hw : 0 < 1+Cfg.weight*(bins Sale.M:ℚ) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg Cfg.weight_pos.le (bins_pos hm).le)
  apply le_of_mul_le_mul_left _ hw
  linarith only [hs,rule,mul_le_mul_of_nonneg_left le Cfg.weight_pos.le,
    mul_le_mul_of_nonneg_right hdebit ht,mul_nonneg (slack_nn Sale.M (n+1)) ht]

namespace Comparison
variable (c : Comparison g a av es q)
include c

theorem levels (n : ℕ) (hp : g.free ⊆ P) (hl : lift g a av es n P x) :
    g.bill (answer g es q P n) ≤ (Cfg.r + slack Sale.M n)*g.value x := by
  induction n generalizing P x with
  | zero =>
    rw [initial_slack]
    exact (g.ordinary_cut c.possible es c.listed (g.flow_cut (supported hl))).2
  | succ n ih =>
    have hT := R67.LP.value_nn (g:=g) (supported hl).nn
    have hs : g.bill (answer g es q P (n+1)) ≤ g.bill (q P).stop :=
      (policy g es q).le_stop g n P
    by_cases hn : g.serves P
    · exact hs.trans ((c.idle _ hn).trans_le
        (mul_nonneg (add_nonneg Cfg.r_pos.le (slack_nn _ _)) hT))
    rw [lift] at hl
    obtain ⟨hf,hnext⟩ := hl
    obtain ⟨w,A,hw,hb,hh⟩ := hnext hn
    choose z hz using hh
    have ht := g.y_cover c.possible es c.listed (g.flow_cut hf)
    have hd := c.decision hp hn ht hw hb (fun i => g.value (z i)) (fun i => (hz i).2.1)
    refine one_level _ _ n _ hT hs hd (fun i => R67.LP.monotone (hz i).1) ?_
    intro j
    have hi := ih (hp.trans subset_union_left) (hz j).2.2
    rw [← c.same P hp hn j] at hi
    exact ((policy g es q).le_child g n P j).trans (add_le_add_right hi _)

theorem fractional (hl : projection g a av es (R65.depth Sale.M) x) :
    g.bill (answer g es q g.free (R65.depth Sale.M)) ≤ Cfg.r*g.value x := by
  obtain ⟨_,y,hxy,_,hh⟩ := hl
  obtain ⟨z,hyz,hz⟩ := hh c.possible
  have h := c.levels _ (Subset.refl _) hz
  rw [end_slack Sale.M_pos,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((R67.LP.monotone hyz).trans (R67.LP.monotone hxy)) Cfg.r_pos.le)

end Comparison
end
end R65.Journal

