import RP.SF85.NoRequest
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)
open Rates (b₀ χ)
variable (w : Family a) (hr : r ∈ T) (hu : U ∈ g.active r.old)
variable (hd : (owners g P F (word g U)).card=2)

include hr hu hd


omit [DecidableEq D] [Fintype E] in
theorem true_quote (hw : g.width F (Net.tag U)=2) :
    let i := word g U
    Rates.rho 5 (amount2 g P F r i) ≤ splitFee a (Net.tag U) := by
  have ht := a.split_rate hr hu (hw.trans hd.symm) hd.ge
  rw [hd] at ht
  exact ht

omit [DecidableEq D] [Fintype E] in
theorem full_or_weak (hw : g.width F (Net.tag U)=2) (hb : requested g P F T r (word g U)
    ∨ g.x P h (word g U)>1 ∨ amount2 g P F r (word g U)+amount3 g P F T r (word g U)=0) :
    let i := word g U
    let fee := Rates.share (flag g P h i) (amount2 g P F r i) (amount3 g P F T r i)
    fee ≤ splitFee a (Net.tag U) ∨ (fee≤1 ∧ discarded g P h i=1) := by
  intro i fee
  unfold fee Rates.share
  split
  next he =>
    have hx : g.x P h (word g U) ≤ 1 := le_of_not_gt
      fun h' => (show (true:Bool)≠false by decide) ((decide_eq_true h').symm.trans he.1)
    obtain ⟨J,hj,hh⟩ := hb.resolve_right (not_or.mpr ⟨hx.not_gt,he.2.ne'⟩)
    by_cases ho : i ∈ Badge.omitted g P h periods
    · exact .inr ⟨le_rfl,ite_eq_left ho⟩
    exact .inl (a.pays_all hr hu (hw.trans hd.symm) hd.ge hj hh hx ho).ge
  exact .inl (true_quote (a:=a) hr hu hd hw)

theorem payment (hw : g.width F (Net.tag U)=2) {b : ℚ}
    (hb : b≤splitFee a (Net.tag U) ∨ (b≤1 ∧ discarded g P h (word g U)=1)) :
    let i := word g U
    (v.face i).paysTwo (v.result i) b ≤ v.net r U + discarded g P h i := by
  intro i
  have hq := v.quote (appears_public a.clock hr hu)
  have hr' := v.exact_both hr hu hd hw
  have he := hq.2.2.2.2.2
  rcases hb with hl|⟨hx,ho⟩
  · exact ((v.face i).nondecreasing _ he hl).trans
      (hr'.trans (le_add_of_nonneg_right (discarded_nn ..)))
  have hf := offset_ok a (appears_public a.clock hr hu)
  have hz : Rates.W-(v.face i).b*(v.result i).v ≤ v.net r U := by
    have hu' : (v.result i).t ≤ (v.result i).v := he
    have hb := ((v.face i).nondecreasing _ hu' (split_nonneg a (Net.tag U))).trans hr'
    have h₀ : 0≤(v.result i).t*(1-(v.face i).d) :=
      mul_nonneg hq.2.2.2.2.1 (sub_nonneg.mpr hf.2)
    rw [Rates.Window.paysTwo,mul_zero,zero_add] at hb
    exact (le_add_of_nonneg_right (mul_nonneg Rates.Jpos.le h₀)).trans hb
  rw [ho]
  exact ((v.face i).less_whole _ hx hq.2.1 hq.2.2.2.2.1 he hf.1).trans (add_le_add hz le_rfl)

theorem paid_pair (hw : g.width F (Net.tag U)=2) :
    v.whole r U ≤ v.cashAt w r U + discarded g P h (word g U) := by
  let i := word g U
  let m := amount2 g P F r i
  let n := amount3 g P F T r i
  have hm : m+n ≤ 2 := (combined g P F T r i).trans_eq hd
  have hi := appears_public a.clock hr hu
  rw [v.pieces,add_right_comm]
  by_cases ht : requested g P F T r i ∨ 1<g.x P h i ∨ m+n=0
  · refine (v.terminal_quote w hr hu hd (.inr hw)).trans (add_le_add ?_ le_rfl)
    exact (v.raised hi hm).1.trans (v.payment hr hu hd hw (full_or_weak (a:=a) hr hu hd hw ht))
  push Not at ht
  obtain ⟨ht,hx,hpos⟩ := ht
  have h₀ : n=0 := no_requirement ht
  have h₁ : 0<m := by omega
  refine (v.weak_comparison w hr hu hd ht h₁).trans (add_le_add ?_ le_rfl)
  exact (v.without_addition hi (Nat.le_of_add_right_le hm) h₁ hx).1.trans
    (v.payment hr hu hd hw (.inl (true_quote (a:=a) hr hu hd hw)))

theorem many_pair (hw : 3≤g.width F (Net.tag U)) : v.whole r U ≤ v.cashAt w r U := by
  let i := word g U
  have hi := appears_public a.clock hr hu
  have hc := v.high_pair hr hu hd hw
  by_cases hk : a.known i
  · rw [v.pieces]
    refine (v.terminal_quote w hr hu hd (.inl hk)).trans (add_le_add ?_ le_rfl)
    exact (v.raised hi ((combined g P F T r i).trans_eq hd)).2.trans hc
  have he := (v.faced hi).2.2.2.2
  have ht := he.2.1
  rw [he.1] at ht
  exact ((v.below_pair hr hu hd hk).trans (ht.trans hc)).trans (v.income_nn w hr hu)

end Board
end Scene
end Season
end Era
end
end R85
