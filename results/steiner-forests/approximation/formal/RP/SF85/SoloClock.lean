import RP.SF85.ShortExposure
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


omit tune [DecidableEq D] [Fintype E] in
theorem seat_limit (hj : J ∈ working g P F r) (hm : ¬soloNow g P F r J)
    {n : ℕ} (hp : 0<n) (hn : n ≤ count g P F r J) :
    seat g P F r J ≤ k/n := by
  have h₁ : 0<(n:ℚ) := Nat.cast_pos.mpr hp
  have h₂ : (n:ℚ)≤count g P F r J := Nat.cast_le.mpr hn
  exact (div_le_div_of_nonneg_right (due_many hj hm) (h₁.trans_le h₂).le).trans
    (div_le_div_of_nonneg_left k_pos.le h₁ h₂)

omit tune [DecidableEq D] [Fintype E] in
theorem any_day (hj : J ∈ working g P F r) (hm : ¬soloNow g P F r J) :
    seat g P F r J ≤ k/2 := by
  simpa only [Nat.cast_ofNat] using seat_limit hj hm
    (by decide : 0<2) (occupied_two (working_iff.mp hj))

omit tune [DecidableEq D] [Fintype E] in
theorem three_day (hj : J ∈ working g P F r) (hm : ¬soloNow g P F r J)
    (hd : 3≤count g P F r J) : seat g P F r J ≤ k/3 := by
  simpa only [Nat.cast_ofNat] using seat_limit hj hm (by decide : 0<3) hd

theorem plain_gift (hr : r ∈ T) (hu : U ∈ traffic g P F r J) (hn : ¬v.selected J)
    (ho : owners g P F (word g U)={J})
    (hx : a.regular r J ∨ count g P F r J ≤ 4) :
    v.gift r U J=v.normalCash (word g U) := by
  rw [v.given_one ho,paidPure,ite_eq_left (a.root_pure hr hu ho hx),ite_eq_right hn]

theorem solo_basic (hr : r ∈ T) (hs : soloNow g P F r J)
    (hn : ¬v.selected J) (h₀ : 4≤count g P F r J) (hx : a.regular r J) :
    0 ≤ v.surplus J r := by
  have hb (U) (hu : U ∈ traffic g P F r J) : k/2 ≤ v.gift r U J := by
    rw [v.plain_gift hr hu hn (a.singleton_owner hr hu hs) (.inl hx)]
    exact v.high_cash (appears_public a.clock hr (mem_filter.mp hu).1)
  have he := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at he
  have hv : (4:ℚ)≤(traffic g P F r J).card := by exact_mod_cast h₀
  rw [surplus,Season.resources,receipts,due_solo hs]
  linarith only [he,mul_le_mul_of_nonneg_right hv (half_pos k_pos).le,
    allowance_nn g P F T a.scale a.shift r J]

theorem common_day (hr : r ∈ T) (hj : J ∈ working g P F r)
    (hm : ¬soloNow g P F r J) (hn : ¬v.selected J) (hx : a.regular r J) :
    0 ≤ v.surplus J r := by
  have hb (U) (hu : U ∈ traffic g P F r J) :
      seat g P F r J ≤ v.gift r U J := by
    by_cases ho : (owners g P F (word g U)).card = 1
    · rw [v.plain_gift hr hu hn (singleton hu ho) (.inl hx)]
      exact (any_day hj hm).trans (v.high_cash (appears_public a.clock hr (mem_filter.mp hu).1))
    rw [v.given_many ho,localDues,ite_eq_left hx]
    exact le_add_of_nonneg_left (v.extra_range ..).1
  have he := sum_le_sum hb
  rw [due_share hj] at he
  rw [surplus,Season.resources,receipts]
  exact sub_nonneg.mpr (he.trans (le_add_of_nonneg_right (allowance_nn ..)))

omit tune [DecidableEq D] [Fintype E] in
theorem not_kept (h0 : ¬kept g P F T J) :
    timeSolo g P F T J ≤ ε*age g P F T J := by
  by_cases he : ever g P F T J 2 ∨ ever g P F T J 3
  · exact (lt_of_not_ge fun hx => h0 ⟨he,hx⟩).le
  have hz : (T.filter fun r => phase g P F r J)=∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro r hr
    obtain ⟨hr,hs,hx⟩ := mem_filter.mp hr
    exact he (hx.imp (fun h => ⟨r,hr,hs,h⟩) (fun h => ⟨r,hr,hs,h⟩))
  rw [timeSolo,hz,sum_empty]
  exact mul_nonneg eps_pos.le (age_nn ..)

theorem not_typed (h₀ : ¬kept g P F T J) :
    -2*ε*age g P F T J ≤ v.entire J := by
  have hn : ¬v.selected J := fun h => h₀ h.1
  have he (r) (hr : r ∈ lifetime g P F T J) :
      -(if phase g P F r J then r.len else 0) ≤ v.surplus J r*r.len := by
    obtain ⟨hr,hj⟩ := mem_filter.mp hr
    have hp := working_iff.mpr hj
    split
    · simpa using mul_le_mul_of_nonneg_right (v.daily_floor hp) r.pos.le
    next hc =>
      rw [neg_zero]
      apply mul_nonneg _ r.pos.le
      by_cases hx : a.regular r J
      · by_cases hm : soloNow g P F r J
        · have hs := mt (And.intro hm) hc
          have ht := occupied_two hj
          exact v.solo_basic hr hm hn (by omega) hx
        exact v.common_day hr hp hm hn hx
      exact v.for_each hx
  have hh := sum_le_sum he
  rw [sum_neg_distrib,←sum_filter] at hh
  have heq : (lifetime g P F T J).filter (fun r => phase g P F r J) =
      T.filter (fun r => phase g P F r J) := by
    ext r
    simp only [lifetime,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    rcases h.2.2 with h|h <;> omega
  rw [heq] at hh
  refine le_trans ?_ hh
  have hl := not_kept h₀
  unfold timeSolo at hl
  linarith only [hl,mul_nonneg eps_pos.le (age_nn g P F T J)]

end Board
end Scene
end Season
end Era
end
end R85
