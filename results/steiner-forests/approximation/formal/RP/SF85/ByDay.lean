import RP.SF85.Intake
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


abbrev Journal (V E D : Type) := Era V E → Mask D → ℚ
def byDay (J : Finset V) (f : Journal V E D) (r : Era V E) :=
  v.surplus J r+credits g P F J f r

omit tune [DecidableEq D] [Fintype E] in
theorem no_credit (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :
    solvent g P F T J (fun _ _ => 0) := by simp [solvent,credits]

theorem daily_sum {f : Journal V E D} (hs : solvent g P F T J f) :
    (∑ r ∈ lifetime g P F T J,v.byDay J f r*r.len) ≤ v.entire J := by
  simp only [byDay,add_mul,sum_add_distrib]
  exact add_le_of_nonpos_right hs

theorem daily {f : Journal V E D} (hs : solvent g P F T J f)
    (hh : ∀ r ∈ T,J ∈ working g P F r → 0 ≤ v.byDay J f r) : 0 ≤ v.entire J := by
  apply le_trans _ (v.daily_sum hs)
  exact sum_nonneg fun r hr => mul_nonneg
    (hh r (mem_filter.mp hr).1 (working_iff.mpr (mem_filter.mp hr).2)) r.pos.le

theorem by_day (J : Finset V) (f : Journal V E D) (r : Era V E) :
    v.byDay J f r =
      (∑ U ∈ traffic g P F r J, (v.gift r U J + f r (word g U)))+
      allowance g P F T a.scale a.shift r J - due g P F r J := by
  rw [sum_add_distrib,byDay,surplus,Season.resources,receipts,credits]
  ring

theorem sufficient_today {f : Journal V E D} {z : ℚ}
    (hh : due g P F r J + z ≤ ∑ U ∈ traffic g P F r J, (v.gift r U J+f r (word g U))) :
    z ≤ v.byDay J f r := by
  rw [v.by_day]
  linarith only [hh,allowance_nn g P F T a.scale a.shift r J]

theorem enough_today {f : Journal V E D} {e : ℚ}
    (hj : J ∈ working g P F r)
    (hh : ∀ U ∈ traffic g P F r J,seat g P F r J+e ≤ v.gift r U J+f r (word g U)) :
    (count g P F r J:ℚ)*e ≤ v.byDay J f r := by
  apply v.sufficient_today
  have ht := sum_le_sum hh
  rw [sum_add_distrib,due_share hj,sum_const,nsmul_eq_mul] at ht
  exact ht

theorem bypass {f : Journal V E D} (hn : ¬a.regular r J)
    (hh : ∀ U ∈ traffic g P F r J,0 ≤ v.gift r U J+f r (word g U)) :
    0 ≤ v.byDay J f r := by
  rw [v.by_day]
  exact sub_nonneg.mpr ((can_claim hn).trans (le_add_of_nonneg_left (sum_nonneg hh)))

theorem worst_day (hn : ¬a.regular r J) (ha : assisted g P F T r J)
    (f : Journal V E D) : pad + credits g P F J f r ≤ v.byDay J f r := by
  rw [byDay,surplus,Season.resources,receipts,can_cover hn ha]
  have hb := sum_nonneg (s:=traffic g P F r J) (fun U _ => v.gift_nn r U J)
  exact add_le_add (by linarith only [hb]) le_rfl

theorem for_each (v : Board a cfg s₀ τ) (hn : ¬a.regular r J) : 0 ≤ v.surplus J r := by
  rw [surplus,Season.resources,receipts]
  exact sub_nonneg.mpr ((can_claim hn).trans
    (le_add_of_nonneg_left (sum_nonneg fun U _ => v.gift_nn r U J)))

theorem daily_floor (hj : J ∈ working g P F r) : -1 ≤ v.surplus J r := by
  rw [surplus,Season.resources,receipts]
  linarith only [due_all hj,allowance_nn g P F T a.scale a.shift r J,
    sum_nonneg (s:=traffic g P F r J) (fun U _ => v.gift_nn r U J),show 2*k≤1 by decide +kernel]

end Board
end Scene
end Season
end Era
end
end R85
