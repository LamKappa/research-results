import RP.SF85.AllLevels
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

namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] 
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Sweep
open Tickets (Page)

def Uniform (cfg : Setup) (g : Net V E D) : Prop :=
  ∀ P F h Y T, Covered g P F h Y T cfg

theorem personal [QCode D] [Nonempty D] (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (hm : supports cfg) (hpay : Uniform cfg g) : Pointwise g P h hp cfg := by
  let : Nonempty V := ⟨(g.ask (Parcel.first D)).1⟩
  intro F hf A q K L hL
  obtain ⟨T,hT⟩ := Clock.build hL 0
  obtain ⟨p,hp₁⟩ := g.routes_of_completion hf.serves
  have hV := (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true F)
  refine ⟨p,finalMask g P F T,hp₁,?_⟩
  intro v hv hn
  exact receipt (F:=F) hT hh hf hp hp₁ ((g.group_volume hL).trans hV) hm
    (hpay P F h L T) hv hn

theorem assessed [QCode D] [QCode E] (hm : supports cfg) (hpay : Uniform cfg g) (es : List E) :
    cfg.tested g es := by
  intro P hh hp
  let := R85.resident hh hp
  exact personal hh hp hm hpay
end Scene
end Season
end Era
end
end R85
