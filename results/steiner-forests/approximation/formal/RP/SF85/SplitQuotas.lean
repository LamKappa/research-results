import RP.SF85.PureActual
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

def billSeats (g : Net V E D) (P F : Finset E) (r : Era V E) (i : Mask D) :=
  let d := ((owners g P F i).card:ℚ)
  k*((amount2 g P F r i:ℚ)+2*d)/(3*d)

include a
theorem seat_value (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hj : J ∈ owners g P F (word g U)) :
    let d := (↑(owners g P F (word g U)).card:ℚ)
    seat g P F r J ≤
      (2+(if count g P F r J=2 then 1 else 0))*k/(3*d) := by
  intro d
  have h1 := users_present a.clock hr hu
  have h₂ := attending_iff.mp (h1 hj)
  have hd : d ≤ (participants g P F r J).card := by
    rw [attending_defined (h1 hj)]
    unfold d
    exact_mod_cast card_le_card h1
  have hd' : 0 < d := by unfold d;exact_mod_cast card_pos.mpr (show
    (owners g P F (word g U)).Nonempty from ⟨_,hj⟩)
  have hx : due g P F r J ≤ 2*k/d :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) k_pos.le) hd' hd
  have hn : 2 ≤ count g P F r J := occupied_two h₂.1
  rw [seat]
  split
  next h =>
    rw [h,Nat.cast_ofNat]
    exact (div_le_div_of_nonneg_right hx (by norm_num : (0:ℚ)≤2)).trans_eq
      (by field_simp;ring)
  next h =>
    have h3 : (3:ℚ) ≤ count g P F r J :=
      by exact_mod_cast (show 3 ≤ count g P F r J by omega)
    have h4 := div_le_div_of_nonneg_left (due_nn g P F r J) (by norm_num : (0:ℚ)<3) h3
    exact (h4.trans (div_le_div_of_nonneg_right hx (by norm_num))).trans_eq
      (by field_simp;ring)

theorem all_seats (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    ∑ J ∈ owners g P F (word g U),seat g P F r J ≤ billSeats g P F r (word g U) := by
  let S := owners g P F (word g U)
  let d := (S.card:ℚ)
  let f J := (2+(if count g P F r J=2 then 1 else 0):ℚ)
  have hh (J) (hj : J ∈ S) : seat g P F r J ≤ f J * (k/(3*d)) :=
    (a.seat_value hr hu hj).trans_eq (mul_div_assoc ..)
  have he : ∑ J ∈ S, f J = d*2+amount2 g P F r (word g U) := by
    unfold f
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    rfl
  apply (sum_le_sum hh).trans_eq
  rw [←sum_mul,he]
  change _ = k*((amount2 g P F r (word g U):ℚ)+2*d)/(3*d)
  ring


theorem ceiling (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hm : 2 ≤ (owners g P F (word g U)).card) :
    (∑ J ∈ owners g P F (word g U), seat g P F r J) ≤ k := by
  let i := word g U
  let d := ((owners g P F i).card:ℚ)
  have ht : (amount2 g P F r i:ℚ) ≤ d := Nat.cast_le.mpr amount2_le
  have hd : (2:ℚ) ≤ d := by unfold d; exact_mod_cast hm
  exact (a.all_seats hr hu).trans ((div_le_iff₀
    (by change 0 < 3*d;linarith only [hd])).mpr
      (by change k*(_+2*d) ≤ k*(3*d);linarith only [mul_le_mul_of_nonneg_left ht k_pos.le]))

theorem two_seats (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hm : (owners g P F (word g U)).card=2) :
    (∑ J ∈ owners g P F (word g U), seat g P F r J) ≤ Rates.due (amount2 g P F r (word g U)) := by
  refine (a.all_seats hr hu).trans_eq ?_
  simp only [billSeats,hm,Rates.due,Rates.k,k,Nat.cast_ofNat]
  ring

theorem three_seats (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hm : (owners g P F (word g U)).card=3) :
    (∑ J ∈ owners g P F (word g U), seat g P F r J) ≤ k*((amount2 g P F r (word g U):ℚ)+6)/9 := by
  refine (a.all_seats hr hu).trans_eq ?_
  simp only [billSeats,hm,Nat.cast_ofNat]
  ring
end Scene

end Season
end Era
end
end R85
