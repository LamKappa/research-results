import RP.SF167.LateRelief
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable (D₀ : Comparison a cfg) (key : Mask D → D)


theorem covered_two (hb : b ∈ book g T) (hm : mixed g P F (letter g b))
    (hw : weight g F b=2) (hj : j₀ a b ≤ 1) : B.faceDue b≤B.extraCash b := by
  have ht := (B.reserve_ok hb hm).1
  have hz : faceCap a b=0 := by
    change (j₀ a b:ℚ)*(1-((Price.doubleShare (j₀ a b) (decide (weight g F b≠2)):ℕ):ℚ)/2)*Price.K=0
    rcases Nat.eq_zero_or_pos (j₀ a b) with he|he
    · rw [he,Nat.cast_zero,zero_mul,zero_mul]
    rw [show j₀ a b=1 by omega,hw];norm_num [Price.doubleShare]
  rw [reserveFace,hz,zero_add] at ht
  exact sub_nonneg.mp ht

theorem pair_late (hb : b ∈ book g T) (hn : nc g P F b=2)
    (hk : ¬a.known (letter g b)) :
    B.claim b≤B.service D₀ (letter g b) b := by
  have hi : letter g b ∈ g.labels P h := listed a.clock hb
  have hm : mixed g P F (letter g b) := (by decide : 1<2).trans_eq hn.symm
  obtain ⟨hs,hl,_⟩ := indistinct a hb hk
  have hj : j₀ a b≤1 := by have := (site_counts a hb).2.1;omega
  obtain ⟨hp,hq⟩ := (B.price_ok hi).unknown_ok
  have hv := B.ready_ge (letter g b)
  rw [B.due_odd hb hm hs,service,B.pair_income hn,B.loan_no hm hk]
  by_cases hw : weight g F b=2
  · simp only [pairYield,hw,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,
      ite_false,v,back]
    linarith only [hp,hv,B.carry_nn D₀ hi,width_nn a hb hn,
      stranded_one a hb hm hk (hn.trans hw.symm),B.covered_two hb hm hw hj]
  have hc := mul_le_of_le_one_left Price.c0.le (show (j₀ a b:ℚ)≤1 by exact_mod_cast hj)
  simp only [pairYield,decide_eq_true hw,ite_true,v,back]
  linarith only [hq,B.missing_fee D₀ hb hn hk,hv,hc,B.due_cap b,B.extras_ge b]

theorem pair_service (hb : b ∈ book g T) (hn : nc g P F b=2) :
    B.claim b≤B.service D₀ (letter g b) b := by
  by_cases hk : a.known (letter g b)
  · exact B.pair_known D₀ hb hn hk
  exact B.pair_late D₀ hb hn hk

end Brief
end
end R67.Era.Season.Scene
