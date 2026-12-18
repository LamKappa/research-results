import RP.SF85.ThirdClock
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
theorem local_all (a : Scene g P F h Y T) (hj : J ∈ working g P F r) :
    due g P F r J ≤ (∑ _ ∈ traffic g P F r J,localDues a r J)+
      allowance g P F T a.scale a.shift r J := by
  by_cases h : a.regular r J
  · rw [localDues,ite_eq_left h,due_share hj]
    exact le_add_of_nonneg_right (allowance_nn ..)
  exact (can_claim h).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => base_due ..))

theorem local_cover {f : Journal V E D} (hj : J ∈ working g P F r)
    (hh : ∀ U ∈ traffic g P F r J,localDues a r J ≤ v.gift r U J+f r (word g U)) :
    0 ≤ v.byDay J f r := by
  rw [v.by_day]
  exact sub_nonneg.mpr ((local_all a hj).trans (add_le_add (sum_le_sum hh) le_rfl))

theorem sole_three (hr : r ∈ T) (hs : soloNow g P F r J)
    (hj : J ∈ working g P F r) (hx : a.regular r J) (h₀ : ¬ever g P F T J 2) :
    0 ≤ v.byDay J (v.thirdMove J) r := by
  have hn : ¬v.selected J := fun h => h₀ h.2.1
  have he : count g P F r J ≠ 2 := fun h => h₀ ⟨r,hr,hs,h⟩
  have hv := occupied_two (working_iff.mp hj)
  apply v.sufficient_today
  rw [due_solo hs,add_zero]
  by_cases hm : count g P F r J=3
  · have h₁ := sum_le_sum (s:=traffic g P F r J)
      (fun _ hu => v.three_ordinary hr hu hs hm hn)
    rw [sum_const,nsmul_eq_mul,show (traffic g P F r J).card=3 from hm,Nat.cast_ofNat] at h₁
    linarith only [h₁]
  have h₁ := sum_le_sum (s:=traffic g P F r J)
    (fun _ hu => v.third_routine hr hu hn (a.singleton_owner hr hu hs) (.inl hx))
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ : (4:ℚ) ≤ (traffic g P F r J).card := by
    change (4:ℚ)≤ count g P F r J
    exact_mod_cast (show 4≤count g P F r J by omega)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (half_pos k_pos).le]

theorem third_off (hv : v.capacity) (hr : r ∈ T)
    (hn : ¬a.regular r J) (ha : assisted g P F T r J) :
    0 ≤ v.byDay J (v.thirdMove J) r := by
  apply le_trans _ (v.worst_day hn ha _)
  unfold credits thirdMove
  rw [←mul_sum]
  have hx := v.early_cost hv ((triples_size g P F T J).trans (by decide : 3≤5)) hr J
  norm_num [Rates.h]
  linarith only [hx,pad_nn]

theorem three_duration (hv : v.capacity) (h₀ : kept g P F T J)
    (h₂ : ¬ever g P F T J 2) : 0 ≤ v.entire J := by
  have h₃ := h₀.1.resolve_left h₂
  have hn : ¬v.selected J := fun h => h₂ h.2.1
  apply v.daily (v.third_fair J)
  intro r hr hj
  by_cases ha : assisted g P F T r J
  · by_cases hx : a.regular r J
    · by_cases hm : soloNow g P F r J
      · exact v.sole_three hr hm hj hx h₂
      exact v.local_cover hj (fun _ hu => v.third_many hr hj hm h₀ h₃ (.inl hx) hn hu)
    exact v.third_off hv hr hx ha
  have hh : ¬soloNow g P F r J := fun h => ha (.inl h)
  have hp : ¬prior g P F T r J := fun h => ha (.inr h)
  exact v.local_cover hj (fun _ hu => v.third_many hr hj hh h₀ h₃ (.inr hp) hn hu)

end Board
end Scene
end Season
end Era
end
end R85
