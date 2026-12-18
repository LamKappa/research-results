import RP.SF85.PairProfile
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

include hr hu


def provision (r : Era V E) (U J : Finset V) (d₂ : ℚ) :=
  (if count g P F r J=2 then d₂ else 0) +
  (if late3 g P F T r J then Rates.P (v.charged (word g U)) else 0) +
  (if count g P F r J≠2 ∧ prior g P F T r J then
     if a.normal r U then Rates.U (v.charged (word g U)) else 0 else 0)

def extras (r : Era V E) (U : Finset V) :=
  ∑ J ∈ owners g P F (word g U),v.extraPrice r J (word g U)

def frontDue (r : Era V E) (U : Finset V) :=
  let i := word g U
  if a.normal r U ∧ amount2 g P F r i+amount3 g P F T r i<(owners g P F i).card then
    Rates.U (v.charged i) else 0

theorem total_provision (d₂ : ℚ) :
    let i := word g U
    (∑ J ∈ owners g P F i,v.provision r U J d₂) ≤
    (amount2 g P F r i:ℚ)*d₂+amount3 g P F T r i*Rates.P (v.charged i)+v.frontDue r U := by
  intro i
  have hh := a.unique_advance hr hu
  have ht := allowed_chairs g P F T r (word g U)
  unfold provision
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,←sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  change ((fronts g P F T r i).card:ℚ)*(if a.normal r U then Rates.U (v.charged i) else 0) ≤
    v.frontDue r U
  by_cases hx : a.normal r U
  · simp only [frontDue,hx,true_and,ite_true]
    split
    · have hy := v.types i
      exact mul_le_of_le_one_left (hy.1.trans hy.2.2.1) (by exact_mod_cast hh)
    next h₀ =>
      have he : (fronts g P F T r (word g U)).card=0 := by omega
      rw [show (fronts g P F T r i).card=0 from he,Nat.cast_zero,zero_mul]
  simp [hx,frontDue]

theorem each_provision (hj : J ∈ owners g P F (word g U)) {d₂ : ℚ} (hd : 0≤d₂)
    (hh : requested g P F T r (word g U) → Rates.M (v.charged (word g U))≤d₂) :
    v.extraPrice r J (word g U) ≤ v.provision r U J d₂ := by
  have hy := v.types (word g U)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hy
  have hJ := a.regular_group hr (mem_filter.mpr ⟨hu,hj⟩)
  by_cases hke : kept g P F T J
  · by_cases hn : count g P F r J=2
    · refine (v.extra_range r J (word g U)).2.trans ((hh ⟨J,hj,.inl ⟨hn,hke⟩⟩).trans ?_)
      unfold provision
      rw [ite_eq_left hn]
      split_ifs <;> linarith only [h₁,h₃]
    by_cases hq : prior g P F T r J
    · simp only [extraPrice,provision,hke,hn,hq,hJ,late3,Ne,not_true_eq_false,not_false_eq_true,
        true_and,and_false,ite_true,ite_false,zero_add]
      split_ifs <;> linarith only [h₄]
    simp [extraPrice,provision,hke,hn,hq,late3]
  simp [extraPrice,provision,hke,late3]
  split_ifs <;> linarith only [hd,h₁,h₃]

theorem extra_limit {d₂ : ℚ} (hd : 0≤d₂)
    (hh : requested g P F T r (word g U) → Rates.M (v.charged (word g U))≤d₂) :
    let i := word g U
    v.extras r U ≤ (amount2 g P F r i:ℚ)*d₂ +
      amount3 g P F T r i*Rates.P (v.charged i)+v.frontDue r U :=
  (sum_le_sum fun _ hj => v.each_provision hr hu hj hd hh).trans (v.total_provision hr hu d₂)

theorem regular_extra :
    let i := word g U
    v.extras r U ≤ (amount2 g P F r i:ℚ)*Rates.M (v.charged i)+
      amount3 g P F T r i*Rates.P (v.charged i)+v.frontDue r U := by
  have ht := v.types (word g U)
  exact v.extra_limit hr hu (ht.1.trans (ht.2.2.1.trans ht.2.2.2.2)) fun _ => le_rfl

theorem little_extra (hn : ¬requested g P F T r (word g U)) :
    v.extras r U ≤ v.frontDue r U := by
  have h₀ := v.extra_limit hr hu (le_rfl : (0:ℚ)≤0) (fun h => (hn h).elim)
  simpa only [no_requirement hn,Nat.cast_zero,mul_zero,zero_mul,zero_add] using h₀

end Board
end Scene
end Season
end Era
end
end R85
