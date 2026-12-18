import RP.SF85.OtherCharge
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


def origin (g : Net V E D) (P F : Finset E) (h : History E)
    (J : Finset V) (Z : Finset (Mask D)) :=
  Z ⊆ g.labels P h ∧ ∀ i ∈ Z, owners g P F i={J}

theorem packet_owner' (ho : owners g P F i={J}) (ha : i ∈ v.menu.enabled)
    (ht : j ∈ v.dial.touched i) : J ∈ owners g P F j := by
  obtain ⟨_,_,d,hd,hj⟩ := Rates.NamedPool.touches.mp ht
  obtain ⟨b,_,hb⟩ := mem_image.mp hd
  have hd' : i d≠0 := hb ▸ v.law.marks i ha b
  have he : g.target P F d=J := mem_singleton.mp (ho ▸ owner_iff.mpr ⟨d,hd',rfl⟩)
  exact owner_iff.mpr ⟨_,hj,he⟩

theorem restricted {Z : Finset (Mask D)} (hz : origin g P F h J Z)
    (hn : J ∉ owners g P F i) : v.netAt Z i=0 := by
  have hx : i ∉ Z := fun hi => hn (by rw [hz.2 _ hi];simp)
  rw [netAt,ite_eq_right hx,outgo,sum_eq_zero,sub_zero]
  intro j hj
  exact ite_eq_right fun he => hn (v.packet_owner' (hz.2 _ hj) he.1 he.2)

def credits (g : Net V E D) (P F : Finset E) (J : Finset V) (f : Era V E → Mask D → ℚ) (r : Era V E) :=
  ∑ U ∈ traffic g P F r J,f r (word g U)

def solvent (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (f : Era V E → Mask D → ℚ) :=
  (∑ r ∈ lifetime g P F T J,credits g P F J f r *r.len) ≤ 0

omit tune [DecidableEq D] [Fintype E] in
theorem all_columns (g : Net V E D) (P F : Finset E) (J : Finset V) (f : Era V E → Mask D → ℚ)
    (h₀ : ∀ r ∈ T,∀ U ∈ g.active r.old,J ∉ owners g P F (word g U) → f r (word g U)=0) :
    (∑ r ∈ lifetime g P F T J,credits g P F J f r*r.len) =
      sumOver g T (fun r U => f r (word g U)) := by
  unfold sumOver
  rw [lifetime,sum_filter]
  apply sum_congr rfl
  intro r hr
  have he : credits g P F J f r*r.len = ∑ U ∈ g.active r.old, f r (word g U)*r.len := by
    rw [credits,traffic,sum_mul,sum_filter]
    refine sum_congr rfl ?_
    intro U hu
    split
    · rfl
    next hh => rw [h₀ r hr U hu hh,zero_mul]
  split
  · exact he
  next hh =>
    have he' : traffic g P F r J=∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hh)
    rw [←he,credits,he',sum_empty,zero_mul]

theorem balance {Z : Finset (Mask D)} (hz : origin g P F h J Z) :
    solvent g P F T J (fun _ => v.netAt Z) := by
  unfold solvent
  rw [all_columns g P F J _ (fun _ _ _ _ hn => v.restricted hz hn),label_bill a.clock (v.netAt Z)]
  exact v.incoming_all hz.1

omit tune [DecidableEq D] [Fintype E] in
theorem solvent.add {z w : Era V E → Mask D → ℚ}
    (hz : solvent g P F T J z) (hw : solvent g P F T J w) :
    solvent g P F T J (fun r i => z r i+w r i) := by
  unfold solvent credits
  simp only [sum_add_distrib,add_mul]
  exact add_nonpos hz hw

omit tune [DecidableEq D] [Fintype E] in
theorem solvent.mul {z : Era V E → Mask D → ℚ}
    (hz : solvent g P F T J z) (ht : 0≤t) :
    solvent g P F T J (fun r i => t*z r i) := by
  unfold solvent credits
  simp only [←mul_sum,mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos ht hz

end Board
end Scene
end Season
end Era
end
end R85
