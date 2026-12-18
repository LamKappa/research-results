import RP.SF85.TimeRoles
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
variable (a : Scene g P F h Y T)


omit tune in
theorem role_two (hj : owners g P F i={J,J'}) (hn : J≠J') (r : Era V E) :
    amount2 g P F r i =
      (if count g P F r J=2 then 1 else 0)+(if count g P F r J'=2 then 1 else 0) := by
  have eq : ∑ K ∈ owners g P F i,(if count g P F r K=2 then (1:ℕ) else 0) =
      amount2 g P F r i := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [←eq,hj,sum_pair hn]

omit tune in
theorem role_three (hj : owners g P F i={J,J'}) (hn : J≠J') (r : Era V E) (T : Finset (Era V E)) :
    amount3 g P F T r i =
      (if late3 g P F T r J then 1 else 0)+(if late3 g P F T r J' then 1 else 0) := by
  have eq : ∑ K ∈ owners g P F i,(if late3 g P F T r K then (1:ℕ) else 0) =
      amount3 g P F T r i := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  rw [←eq,hj,sum_pair hn]

omit tune in
theorem roles_pair (hj : owners g P F i={J,J'}) (hn : J≠J') (r : Era V E) (T : Finset (Era V E)) :
    Family.Profile (count g P F r J) (count g P F r J')
      (amount2 g P F r i) (amount3 g P F T r i) := by
  rw [role_two hj hn,role_three hj hn]
  have h₁ : late3 g P F T r J → count g P F r J=3 := fun h => h.1
  have h₂ : late3 g P F T r J' → count g P F r J'=3 := fun h => h.1
  unfold Family.Profile
  split_ifs <;> (try have h3 := h₁ (by assumption)) <;>
    (try have h4 := h₂ (by assumption)) <;> omega

theorem pair_amount (hm : (owners g P F (word g U)).card=2) (hr : r ∈ T)
    (hu : U ∈ g.active r.old) (hk : a.known (word g U)) (w : Family a)
    {pr : Bool} (hp : pr=true ↔ 1<g.x P h (word g U)) :
    Rates.income pr (amount2 g P F r (word g U)) (amount3 g P F T r (word g U))
      ≤ w.bonus (word g U) := by
  obtain ⟨J,J',hn,he⟩ := card_eq_two.mp hm
  exact w.bonus_lower hr hu hk he hn hp (roles_pair he hn r T)

omit tune in
theorem both_count (hj : J ∈ owners g P F i)
    (hn : count g P F r J=2) :
    0 < amount2 g P F r i :=
  card_pos.mpr ⟨_,mem_filter.mpr ⟨hj,hn⟩⟩

include a in
theorem auxiliary (hr : r ∈ T) (hJ : ever g P F T J 2)
    (hn : count g P F r J≠2) (hj : J ∈ owners g P F (word g U))
    (hu : U ∈ g.active r.old) :
    J ∈ fronts g P F T r (word g U) := by
  have h₁ := occupied_two (active_at hj hu)
  exact mem_filter.mpr ⟨hj,hn,a.larger_before hr hJ (.inl rfl) (by omega)⟩
end Scene

end Season
end Era
end
end R85
