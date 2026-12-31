import RP.SF165.Supply.Fuel.Reconstruct
import RP.SF165.Supply.Fuel.Exact

/-! Credit received at pure occurrences. In both directions the original
crossing supplies a full label that is actually eligible for this payment. -/
namespace R65.Supply.Fuel
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask crossings)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed width_positive realUse)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special credit Charter Limits idleBit savedAt Diagram
  unitShadow shadow ash wide multiple raw luck sponsors leftover)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o o' : Occ V E} {d : D} {e e' : E}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}

    {c : Ledger.Card D} {N : Registers a} {sp ask : Finset (Mask D)}

omit prec₀ in
theorem sigma_nn : 0 ≤ Cfg.σ := by norm_num [Cfg.σ]

variable [Fintype E] [QCode V] [QCode E] [QCode D]
    (M : Round a Z b key L s₀ τ z)
include M

theorem actual (hi : letter g o ∈ a.pureWords J) (hj : j ∈ g.labels P h)
    (hr : Rebate.Receives g P F h T a.paths o j) :
    Cfg.r*(z j).v ≤ credit a z o := by
  have hq : j ∈ Rebate.pool g P F h T a.paths o := by
    simpa only [Rebate.pool,mem_filter,mem_univ,true_and] using hr
  unfold credit
  rw [full_cut hi]
  simp only [mul_one]
  refine le_trans ?_ (single_le_sum (f:=fun i =>
    if i ∈ Rebate.pool g P F h T a.paths o then Cfg.r*(z i).v else 0) ?_ hj)
  · rw [ite_eq_left hq]
  intro i hx
  split
  · exact mul_nonneg Cfg.r_pos.le (M.v_positive hx)
  exact le_rfl

theorem head_rate (hj : Hold g P F h T J) :
    let A := stage a z J
    (A.z+A.U+A.ell)/2+A.far ≤ Cfg.r*(z (finalMask g P F T J)).v+Cfg.σ := by
  intro A
  let H := finalMask g P F T J
  have ht : A=(z H).plan (realUse a H) := by simp only [A,H,stage,ite_eq_left hj]
  refine (M.bounds J).paid.trans ?_
  change A.D ≤ Cfg.r*(z H).v+Cfg.σ
  rw [ht]
  cases hm : Ledger.missing L H
  · exact (M.paid_head hj).receive hm _
  rw [(M.paid_head hj).absent hm _]
  exact add_nonneg (mul_nonneg Cfg.r_pos.le (M.v_positive
    (Bias.basic_label (Bias.basic_head a hj)))) sigma_nn

theorem direct (hi : i ∈ otherBasic a J) : Rebate.Direct g P F T J i := by
  obtain ⟨hne,hpure⟩ := Bias.other.mp hi
  obtain ⟨_,hk,ho⟩ := mem_filter.mp hpure
  obtain ⟨r,hr,U,hu,he,h₀⟩ := hk.1 J (by rw [ho];simp)
  exact ⟨ho,hne,r,hr,U,hu,he,h₀.trans ((a.high J).trans M.book.short)⟩

theorem direct_income (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hi : letter g o ∈ otherBasic a J) (hw : weight g F o=2)
    (he : e ∈ crossings g F o) (hl : a.paths e=finalMask g P F T J) :
    let A := stage a z J
    (A.z+A.U+A.ell)/2+A.far ≤ credit a z o+Cfg.σ := by
  intro A
  have hr : Rebate.Receives g P F h T a.paths o (finalMask g P F T J) :=
    ⟨⟨e,he,hl⟩,J,hj,.inr ⟨hw,hp,.inl ⟨rfl,direct M hi⟩⟩⟩
  exact (head_rate M hj).trans (add_le_add_left
    (actual M (Bias.other.mp hi).2 (Bias.basic_label (Bias.basic_head a hj)) hr) _)

theorem sponsor_income (hj : Hold g P F h T J) (hp : Fav g P F h T J)
    (hi : letter g o=finalMask g P F T J) (hw : weight g F o=2)
    (he : e ∈ crossings g F o) (hs : i ∈ sponsors a L s₀ z J) (hl : a.paths e=i) :
    (stage a z J).z ≤ credit a z o := by
  obtain ⟨ho,hp',hi',hq⟩ := mem_filter.mp hs
  have h₁ := Bias.other_label ho
  have h₂ : Ledger.missing L i=false := decide_eq_false (not_not.mpr hi')
  have hv : Cfg.floorv ≤ (z i).v := (M.terms.money _ h₁).range.2.2.2.2.2.1 h₂ hq
  have hr : Rebate.Receives g P F h T a.paths o i :=
    ⟨⟨e,he,hl⟩,J,hj,.inr ⟨hw,hp,.inr ⟨hi,hp'⟩⟩⟩
  have hm : letter g o ∈ a.pureWords J := hi.symm ▸ Bias.basic_head a hj
  exact (M.bounds J).sponsor.trans ((mul_le_mul_of_nonneg_left hv Cfg.r_pos.le).trans
    (actual M hm h₁ hr))

end
end R65.Supply.Fuel
