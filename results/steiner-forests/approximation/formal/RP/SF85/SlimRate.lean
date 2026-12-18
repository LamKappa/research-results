import RP.SF85.ClockRate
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


omit [DecidableEq D] [Fintype E] in
theorem offset_ok (a : Scene g P F h Y T) (hi : i ∈ g.labels P h) :
    0 ≤ offset g P h i ∧ offset g P h i ≤ 1 := by
  have hh := Net.range_x a.history hi
  have hd := Rates.decay_unit hh.1 hh.2
  exact ⟨hd.nn,hd.le⟩

theorem small_nonpriority (hi : i ∈ g.labels P h) (hn : ¬1 < g.x P h i) :
    N+3*γ*v.charged i-γ*v.debit i ≤ v.slimCash i ∧
    k/3+Rates.ω*p+4*γ*v.charged i ≤ v.slimCash i := by
  unfold slimCash
  split
  next hv =>
    have h₀ := (v.earns hi hv).2.1.2
    rw [ite_eq_right (show ¬(v.dial.price i).pr=true from
      fun h => hn (of_decide_eq_true h))] at h₀
    obtain ⟨hd,_,he,_⟩ := v.sound.matches hi
    unfold Rates.Window.thin at h₀
    rw [hd,he] at h₀
    exact h₀
  have h₁ := (v.external_ok i).2
  have h₂ := (v.debit_ok hi).1
  norm_num [Rates.N,Rates.γ,Rates.k,k,p,Rates.ω,Rates.p] at h₁ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem width_rate (hi : i ∈ g.labels P h) :
    N₅+4*γ*v.charged i ≤ v.slimCash i := by
  unfold slimCash
  split
  next hv =>
    have hg := (v.earns hi hv).2.1.1
    unfold Rates.Window.wide at hg
    rw [(v.sound.matches hi).1] at hg
    exact hg
  have h₁ := (v.external_ok i).2
  norm_num [Rates.N₅,Rates.γ,Rates.k,p,Rates.ω,Rates.p] at h₁ ⊢
  linarith only [h₁]

theorem line_rate (hi : i ∈ g.labels P h) :
    offset g P h i*(N+3*γ*v.charged i-γ*v.debit i)+
    (1-offset g P h i)*(N₅+4*γ*v.charged i) ≤ v.slimCash i := by
  by_cases hx : 1<g.x P h i
  · unfold slimCash
    split
    next hv =>
      have hg := (v.earns hi hv).2.1.2
      rw [ite_eq_left (show (v.dial.price i).pr=true from decide_eq_true hx)] at hg
      have h₀ := hg.1
      obtain ⟨hd,_,he,_⟩ := v.sound.matches hi
      unfold Rates.Window.line Rates.Window.thin Rates.Window.wide at h₀
      rw [hd,he] at h₀
      exact h₀
    have h₁ : N+3*γ*v.charged i-γ*v.debit i ≤ 1 := by
      have hl := (v.external_ok i).2
      have hc := (v.debit_ok hi).1
      norm_num [Rates.N,Rates.γ,Rates.k,p,Rates.ω,Rates.p] at hl ⊢
      linarith only [hl,hc]
    have h₂ : N₅+4*γ*v.charged i ≤ 1 := by
      have hl := (v.external_ok i).2
      norm_num [Rates.N₅,Rates.γ,Rates.k,p,Rates.ω,Rates.p] at hl ⊢
      linarith only [hl]
    have h₀ := offset_ok a hi
    linarith only [mul_le_mul_of_nonneg_left h₁ h₀.1,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₀.2)]
  have he : offset g P h i=1 := Rates.decay_low (Net.range_x a.history hi).1 (le_of_not_gt hx)
  rw [he,one_mul,sub_self,zero_mul,add_zero]
  exact (v.small_nonpriority hi hx).1

omit [DecidableEq D] [Fintype E] in
theorem decays (a : Scene g P F h Y T) (hi : i ∈ g.labels P h) :
    (1+offset g P h i)*g.publicTime P h i ≤ 2*g.lastVisit P h i := by
  have hp := Net.exposure_iff.mpr hi
  have hq := Net.endpoint_pos a.history hi
  have he : 1+offset g P h i ≤ 2/g.x P h i :=
    (add_le_add_right (min_le_right _ _) _).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (by unfold Net.x;field_simp)

end Board
end Scene
end Season
end Era
end
end R85
