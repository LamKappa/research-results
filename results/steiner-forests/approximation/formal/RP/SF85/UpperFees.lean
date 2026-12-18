import RP.SF85.PriorityCash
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

def fund (v : Board a cfg s₀ τ) (c : Policy g P F T) (r : Era V E) (U : Finset V) :=
  v.reserve U + Rates.Q*v.long.proceeds v.full r U +
    Rates.θ*v.rootsOnly.proceeds c r U + 2*a.contactFee r U

def yieldAt (a : Scene g P F h Y T) (c : Policy g P F T) (Q : Partition V)
    (v : Prices D) :=
  sumOver g T (fun _ U => a.chance c Q (word g U)*v (word g U))

def capPrice := p+4*ε+(4*periods+6)*tiny

theorem sound_total [Nonempty V] {A B : Partition V}
    (ha : Grouped V cfg.b A) (hb : Grouped V cfg.b B) (c : Policy g P F T) :
    Rates.θ * yieldAt a c A s₀ + (1-Rates.θ)*yieldAt a v.full B s₀ +
      sumOver g T (v.fund c) ≤ capPrice*g.bill F := by
  obtain ⟨S,hS⟩ := v.use_one_selection
  let price := (p+4*ε+4*periods*tiny)*g.bill F
  have h₁ : yieldAt a c A s₀ + sumOver g T (v.rootsOnly.proceeds c) ≤ price :=
    furnished v ha c v.rootsOnly
  have h₂ : yieldAt a v.full B s₀ + sumOver g T (v.long.proceeds v.full) ≤ price :=
    furnished v hb v.full v.long
  have h₃ : yieldAt a v.full B s₀ + sumOver g T ((v.short S).proceeds v.full) ≤ price :=
    furnished v hb v.full (v.short S)
  have h₄ := mul_nonneg tiny_pos.le (g.bill_nn F)
  unfold fund capPrice
  rw [total_add,total_add,total_add,total_mul,total_mul,total_mul]
  unfold price at h₁ h₂ h₃
  norm_num [Rates.θ,Rates.ω,β,Rates.Q] at hS ⊢
  linarith only [h₁,h₂,h₃,h₄,hS,a.total_contacts]

theorem fund_nn (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (c : Policy g P F T) : 0 ≤ v.fund c r U := by
  have h := appears_public a.clock hr hu
  have he := v.quote h
  exact add_nonneg (add_nonneg (add_nonneg (v.income_bounds h he.2.2.1 he.2.2.2.1).1
    (mul_nonneg Rates.Qpos.le (v.long.nonnegative _ hr hu)))
    (mul_nonneg Rates.ωpos.le (v.rootsOnly.nonnegative c hr hu)))
    (mul_nonneg (by norm_num) (by unfold contactFee;split <;> norm_num))

theorem emergency (hr : r ∈ T) (hu : U ∈ g.active r.old) (ht : a.latePoint r U)
    (c : Policy g P F T) : 2 ≤ v.fund c r U := by
  have h := appears_public a.clock hr hu
  have he := v.quote h
  unfold fund
  rw [contactFee,ite_eq_left ht,mul_one]
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (v.income_bounds h he.2.2.1 he.2.2.2.1).1
    (mul_nonneg Rates.Qpos.le (v.long.nonnegative _ hr hu)))
    (mul_nonneg Rates.ωpos.le (v.rootsOnly.nonnegative c hr hu)))
end Board
end Scene
end Season
end Era
end
end R85
