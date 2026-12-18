import RP.SF85.QuoteSides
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


def proposal (r : Era V E) (U : Finset V) :=
  let i := word g U
  (v.face i).ask (amount2 g P F r i) (amount3 g P F T r i)

theorem first_comparison (hn : ¬a.normal r U)
    (hh : a.known (word g U) ∨ g.width F (Net.tag U)=2) :
    v.whole r U ≤ v.proposal r U + v.piece w r U := by
  let i := word g U
  let m := amount2 g P F r i
  let n := amount3 g P F T r i
  obtain ⟨ha,_,_,hp,he,_⟩ := v.faced (appears_public a.clock hr hu)
  have h₁ := ((v.face i).first_two m n).1
  have h₂ := v.pair_assess hr hu hd
  have h₃ := v.regular_extra hr hu
  dsimp only [i] at h₁
  rw [Rates.Window.first,Rates.Window.ordinary,ha,hp,he] at h₁
  simp only [frontDue,hn,false_and,ite_false,add_zero] at h₂ h₃
  have h₄ := v.pass_no_base w hr hu hd hh
  unfold ratioPay at h₄
  unfold proposal
  linarith only [h₁,h₂,h₃,h₄]

theorem full_comparison (hn : a.normal r U) (hs : v.faithful (word g U)) :
    v.whole r U ≤ v.proposal r U + v.piece w r U := by
  let i := word g U
  let m := amount2 g P F r i
  let n := amount3 g P F T r i
  obtain ⟨ha,_,_,hp,he,_⟩ := v.faced (appears_public a.clock hr hu)
  have h₁ := ((v.face i).first_two m n).2
  have h₂ := v.pair_assess hr hu hd
  have h₃ := v.regular_extra hr hu
  dsimp only [i] at h₁
  rw [Rates.Window.second,Rates.Window.ordinary,ha,hp,he] at h₁
  simp only [frontDue,hn,true_and,ite_true,hd] at h₂ h₃
  have h₄ := v.pass_regular w hr hu hd hn hs
  unfold ratioPay at h₄
  unfold proposal
  linarith only [h₁,h₂,h₃,h₄]

theorem reduced_comparison (hn : a.normal r U) (hs : ¬v.faithful (word g U)) :
    v.whole r U ≤ v.proposal r U + v.piece w r U := by
  let i := word g U
  let m := amount2 g P F r i
  let n := amount3 g P F T r i
  obtain ⟨ha,_,_,hp,he,_⟩ := v.faced (appears_public a.clock hr hu)
  have h₂ := v.pair_assess hr hu hd
  have h₄ := v.pass_shrunk w hr hu hd hn
  simp only [hn,ite_true] at h₂
  unfold ratioPay at h₄
  unfold proposal
  rcases v.partial_credit hr hu hn hs with ⟨ht,h₃⟩|⟨ht,hm,hx,h₃⟩
  · have h₁ := (v.face i).less_two m n (ht.trans_eq hd)
    dsimp only [i] at h₁
    rw [Rates.Window.third,Rates.Window.ordinary,ha,hp,he] at h₁
    linarith only [h₁,h₂,h₃,h₄]
  have h₁ := (v.face i).both_two m n (ht.trans hd) hm (decide_eq_false hx.not_gt)
  dsimp only [i] at h₁
  rw [Rates.Window.ordinary,ha,hp,he] at h₁
  linarith only [h₁,h₂,h₃,h₄]

theorem terminal_quote (hh : a.known (word g U) ∨ g.width F (Net.tag U)=2) :
    v.whole r U ≤ v.proposal r U + v.piece w r U := by
  by_cases hn : a.normal r U
  · by_cases hs : v.faithful (word g U)
    · exact v.full_comparison w hr hu hd hn hs
    exact v.reduced_comparison w hr hu hd hn hs
  exact v.first_comparison w hr hu hd hn hh

end Board
end Scene
end Season
end Era
end
end R85
