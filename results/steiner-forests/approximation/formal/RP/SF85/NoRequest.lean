import RP.SF85.QuotePair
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


theorem weak_comparison (hrq : ¬requested g P F T r (word g U))
    (hm : 0 < amount2 g P F r (word g U)) :
    let i := word g U
    v.whole r U ≤ (v.face i).weak (amount2 g P F r i)+v.piece w r U := by
  intro i
  let m := amount2 g P F r i
  have hv : v.whole r U ≤ v.extras r U+if a.normal r U then Rates.due m else 0 :=
    v.pair_assess hr hu hd
  have he : (v.face i).D=v.charged i := (v.faced (appears_public a.clock hr hu)).2.2.2.2.1
  by_cases hn : a.normal r U
  · rw [ite_eq_left hn] at hv
    by_cases hs : v.faithful i
    · have hx := v.little_extra hr hu hrq
      have ht : m ≤ 2 := amount2_le.trans_eq hd
      have hc : v.frontDue r U = if m=1 then Rates.U (v.charged i) else 0 := by
        change 0<m at hm
        have hz : m<2 ↔ m=1 := by omega
        simp only [frontDue,hn,true_and,no_requirement hrq,Nat.add_zero,hd]
        exact if_congr hz rfl rfl
      rw [hc] at hx
      have h₁ := ((v.face i).weak_one m).2
      rw [he] at h₁
      have ha : Rates.gain (v.face i).a b₀ ≤ v.piece w r U := v.full_gain w hr hu hn hs
      linarith only [h₁,hv,hx,ha]
    obtain ⟨hx,hb⟩ := v.minimal_cost hr hu hn hs hrq
    have h₀ : m=1 := le_antisymm (Nat.le_of_lt_succ (hx.trans_eq hd)) hm
    have h₁ := (v.face i).weak_two m h₀
    rw [he] at h₁
    have ha : Rates.gain (v.face i).a (b₀-Rates.ω) ≤ v.piece w r U := v.basic_gain w hr hu hn
    linarith only [h₁,hv,hb,ha]
  rw [ite_eq_right hn,add_zero] at hv
  have hx := v.little_extra hr hu hrq
  have hz : v.frontDue r U = 0 := ite_eq_right (fun h => hn h.1)
  rw [hz] at hx
  exact (hv.trans hx).trans (add_nonneg ((v.face i).weak_one m).1 (v.piece_nn w hr hu))

theorem exact_both (hw : g.width F (Net.tag U)=2) :
    (v.face (word g U)).paysTwo (v.result (word g U)) (splitFee a (Net.tag U))
      ≤ v.net r U := by
  let i := word g U
  have h₁ := a.two_credit hr hu hd hw
  have h₂ : v.tau i = v.back i := ite_eq_left hd
  have hf : 0 ≤ v.part i*firstPart g F (Net.tag U) :=
    mul_nonneg (v.quote (appears_public a.clock hr hu)).1 (one_part_nn ..)
  have ha : (v.part i-v.back i)*splitFee a (Net.tag U)+v.back i*(1-offset g P h i) ≤
      v.rebateAt (Net.tag U) := by
    simp only [rebateAt,h₁,show g.sig (Net.tag U)=i from rfl,h₂]
    linarith only [hf]
  have ht := v.slimBase hw.ge _ ha r
  rw [Nat.cast_ofNat] at ht
  have hh : (2*R85.u-p)*2-2*R85.u=W := by decide +kernel
  rw [hh] at ht
  change W-s₀ i*v.part i+R85.J*((v.part i-v.back i)*splitFee a (Net.tag U)+
    v.back i*(1-offset g P h i)) ≤ _
  linarith only [ht]

theorem high_pair (hw : 3≤g.width F (Net.tag U)) :
    (v.face (word g U)).back (v.result (word g U)) ≤ v.net r U := by
  let i := word g U
  have h₁ := appears_public a.clock hr hu
  have h₂ : v.tau i = v.back i := ite_eq_left hd
  have hf := mul_nonneg (v.quote h₁).1 (one_part_nn g F (Net.tag U))
  have hg := mul_nonneg (sub_nonneg.mpr (v.tau_range h₁).2) (split_nonneg a (Net.tag U))
  have hx := v.low_rebate h₁ (Net.tag U) rfl
  have ha : -(v.back i*offset g P h i) ≤ v.rebateAt (Net.tag U) := by
    have hx' : v.part i*firstPart g F (Net.tag U)+(v.part i-v.tau i)*splitFee a (Net.tag U)
        ≥ 0 := add_nonneg hf hg
    rw [←h₂]
    linarith only [hx',hx]
  have ht := v.slimBase hw _ ha r
  rw [Nat.cast_ofNat,show (2*R85.u-p)*3-2*R85.u=W+Rates.C from by decide +kernel] at ht
  change W+Rates.C-s₀ i*v.part i-R85.J*offset g P h i*v.back i ≤ _
  linarith only [ht]

end Board
end Scene
end Season
end Era
end
end R85
