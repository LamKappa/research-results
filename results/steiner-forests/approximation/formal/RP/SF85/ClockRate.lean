import RP.SF85.LongSubrow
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


def debit (i : Mask D) := v.dial.chargeRate i
def normalCash (i : Mask D) :=
  if i ∈ v.menu.enabled then (v.dial.price i).I (v.result i) else 1
def slimCash (i : Mask D) :=
  if i ∈ v.menu.enabled then (v.dial.price i).I' (v.result i) else 1

theorem debit_ok (hi : i ∈ g.labels P h) : 0≤v.debit i ∧ v.debit i ≤ 1 := by
  have hb := v.sound.budget_limit hi
  exact ⟨hb.1,hb.2.1.trans ((sub_le_self _ (Rates.unonneg _)).trans
    ((v.prices _ hi).2.trans Rates.Jone))⟩

theorem external_ok (i : Mask D) : 0≤v.charged i ∧ v.charged i ≤ p := v.dial.ext_bounds i

theorem earns (hi : i ∈ g.labels P h) (hv : i ∈ v.menu.enabled) :
    (v.dial.price i).common (v.dial.coord i) (v.result i) ∧
    (v.dial.price i).early (v.dial.coord i) (v.result i) ∧
    (v.dial.price i).clock (v.dial.coord i) (v.result i) (v.dial.choice i) :=
  (v.sound.answer hi).1.2.2.1 (fun ha => (v.dial.excluded.mp ha) hv)

theorem pay_scale (hi : i ∈ g.labels P h) :
    k/3+Rates.U (v.charged i) ≤ v.normalCash i ∧
    k/2+Rates.P (v.charged i) ≤ v.normalCash i ∧
    2*k/3+2*Rates.h*v.charged i-Rates.h*v.debit i ≤ v.normalCash i := by
  unfold normalCash
  split
  next hv =>
    obtain ⟨h₁,h₂,h₃,_⟩ := (v.earns hi hv).1
    obtain ⟨hx,_,hy,_⟩ := v.sound.matches hi
    rw [hx] at h₁ h₂
    rw [hx,hy] at h₃
    exact ⟨h₁,h₂,h₃⟩
  have hu := Rates.Umono (v.external_ok i).2
  have hp := Rates.Pmono (v.external_ok i).2
  have hh := mul_le_mul_of_nonneg_left (v.external_ok i).2 Rates.hpos.le
  have he := mul_nonneg Rates.hpos.le (v.debit_ok hi).1
  have h₁ : k/3+Rates.U p ≤ 1 := by decide +kernel
  have h₂ : k/2+Rates.P p ≤ 1 := by decide +kernel
  have h₃ : 2*k/3+2*Rates.h*p ≤ 1 := by decide +kernel
  constructor
  · exact (add_le_add le_rfl hu).trans h₁
  constructor
  · exact (add_le_add le_rfl hp).trans h₂
  linarith only [hh,he,h₃]

theorem by_plan (hi : i ∈ g.labels P h) (t : Plan) :
    (k+t.c)/2+(3*t.a+t.b)*v.charged i-t.a*v.debit i ≤ v.normalCash i ∧
    2*(k+t.c)/5+t.charge (v.charged i) ≤ v.normalCash i := by
  unfold normalCash
  split
  next hv =>
    obtain ⟨h₁,h₂⟩ := (v.earns hi hv).1.2.2.2 t (Rates.plans_mem t)
    obtain ⟨hx,_,hy,_⟩ := v.sound.matches hi
    rw [hx,hy] at h₁
    rw [hx] at h₂
    exact ⟨h₁,h₂⟩
  have h₁ := (v.external_ok i).2
  have h₂ := (v.debit_ok hi).1
  cases t <;> norm_num [Plan.a,Plan.b,Plan.c,Plan.charge,k,p] at h₁ ⊢ <;>
    constructor <;> linarith only [h₁,h₂]

theorem high_cash (hi : i ∈ g.labels P h) :
    k/2 ≤ v.normalCash i :=
  (le_add_of_nonneg_right (show 0 ≤ Rates.P (v.charged i) from
    mul_nonneg (mul_nonneg (by norm_num) Rates.hpos.le) (v.external_ok i).1)).trans (v.pay_scale hi).2.1

end Board
end Scene
end Season
end Era
end
end R85
