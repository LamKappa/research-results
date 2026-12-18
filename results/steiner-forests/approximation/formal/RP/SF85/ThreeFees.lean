import RP.SF85.PairedMoney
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
variable (hd : (owners g P F (word g U)).card=3)
include hd
include hr hu


theorem third_earned (hw : g.width F (Net.tag U)=3) :
    let i := word g U
    (v.face i).paysThree (v.result i) (amount2 g P F r i) ≤ v.net r U := by
  intro i
  have ht := appears_public a.clock hr hu
  have hv : 0≤v.part i := (v.quote ht).1
  have h₁ := v.first_rate ht (Net.tag U) rfl (by omega)
  have h₂ := a.split_rate hr hu (hw.trans hd.symm) (by omega)
  rw [hd,show 2*3+1=(7:ℕ) by decide] at h₂
  have he : v.part i*Rates.rho 7 (amount2 g P F r i) ≤ v.rebateAt (Net.tag U) :=
    (mul_le_mul_of_nonneg_left h₂ hv).trans
      ((le_add_of_nonneg_left (mul_nonneg hv (one_part_nn g F (Net.tag U)))).trans h₁)
  have hh := v.slimBase hw.ge _ he r
  rw [Nat.cast_ofNat,show (2*R85.u-p)*3-2*R85.u=W+Rates.C from by decide +kernel] at hh
  change W+Rates.C-s₀ i*v.part i+R85.J*v.part i*Rates.rho 7 (amount2 g P F r i)≤_
  linarith only [hh]

theorem no_base_three (hn : ¬a.normal r U) :
    let i := word g U
    v.whole r U ≤ (v.face i).large (amount2 g P F r i) := by
  intro i
  have he := v.charge_core hr hu (show 2≤_ by omega)
  have hh := v.regular_extra hr hu
  have hm := (combined g P F T r i).trans_eq hd
  have h₀ := v.types i
  have h₁ := (v.faced (appears_public a.clock hr hu)).2.2.2.2.1
  have h₂ : (amount3 g P F T r i:ℚ) ≤ ((3-amount2 g P F r i:ℕ):ℚ) :=
    Nat.cast_le.mpr (by omega)
  have hx : (v.face i).D=v.charged i := h₁
  rw [Rates.Window.large,hx]
  simp only [hn,ite_false,frontDue,false_and,add_zero] at he hh
  rw [he]
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ h₀.1))

theorem allowance_three (hn : a.normal r U) :
    let i := word g U
    let m := amount2 g P F r i
    v.extras r U ≤ (m:ℚ)*Rates.M (v.charged i)+
      if m<3 then ((2-m:ℕ):ℚ)*Rates.P (v.charged i) + Rates.U (v.charged i) else 0 := by
  intro i m
  let n := amount3 g P F T r i
  have hm := (show m+n≤3 from (combined ..).trans_eq hd)
  have he : v.frontDue r U = if m+n<3 then Rates.U (v.charged i) else 0 := by
    simp only [frontDue,hn,true_and,hd]; rfl
  have hv := v.regular_extra hr hu
  dsimp only at hv
  rw [he,add_assoc] at hv
  refine hv.trans (add_le_add le_rfl ?_)
  change (n:ℚ)*Rates.P (v.charged i)+_ ≤ _
  obtain ⟨hp,_,hu,_,_⟩ := v.types i
  by_cases h : m<3
  · rw [ite_eq_left h]
    by_cases ht : m+n<3
    · rw [ite_eq_left ht]
      exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp) le_rfl
    rw [ite_eq_right ht,add_zero,show n=2-m+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add le_rfl hu
  rw [ite_eq_right h,ite_eq_right (show ¬m+n<3 by omega),show n=0 by omega,Nat.cast_zero,
    zero_mul,add_zero]

theorem adjusted_three (hn : a.normal r U) :
    let i := word g U
    v.whole r U ≤ (v.face i).shifted (amount2 g P F r i) + v.piece w r U := by
  intro i
  have he := v.charge_core hr hu (show 2≤_ by omega)
  rw [ite_eq_left hn] at he
  have h₁ := (add_le_add (v.allowance_three hr hu hd hn) (a.three_seats hr hu hd))
  have hx : (v.face i).D=v.charged i := (v.faced (appears_public a.clock hr hu)).2.2.2.2.1
  have ha : (v.face i).a=s₀ i := rfl
  rw [Rates.Window.shifted,hx,ha,show Rates.k=k from rfl]
  exact le_trans (he.le.trans h₁) (by linarith only [v.basic_gain w hr hu hn])

theorem triple_paid (hw : g.width F (Net.tag U)=3) : v.whole r U ≤ v.cashAt w r U := by
  have hm := v.three_high (appears_public a.clock hr hu) ((amount2_le (r:=r)).trans_eq hd)
  have he := v.third_earned hr hu hd hw
  rw [v.pieces]
  by_cases hn : a.normal r U
  · exact (v.adjusted_three w hr hu hd hn).trans (add_le_add (hm.2.trans he) le_rfl)
  exact (v.no_base_three hr hu hd hn).trans
    ((hm.1.trans he).trans (le_add_of_nonneg_right (v.piece_nn w hr hu)))

end Board
end Scene
end Season
end Era
end
end R85
