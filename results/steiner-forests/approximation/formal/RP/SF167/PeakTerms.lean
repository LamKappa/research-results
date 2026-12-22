import RP.SF167.PeakSavings
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)


open Price (Permits)
def boundAt (b : Occ V E) (L M : Price.Plan) :=
  let s := B.s (letter g b)
  max 0 (max (if 0<u₀ a b then s*Price.d else 0)
    (max (if 0<e₀ a b then Price.earlyLoss s L else 0)
      (if 0<j₀ a b then Price.finalLoss s (twoShare a b)
         (B.kind (letter g b)).preferred M else 0)))

def usePlan (P : Price.Plan) := ∃ role,Permits role P
omit tune in
theorem blank : usePlan Price.zero := ⟨.ordinary,Price.zero_ok _⟩
theorem accepted (hJ : chosenLast g P F h T J) : usePlan (B.phase J) := by
  rw [phase,ite_eq_left hJ]
  exact ⟨_,B.permitted _⟩

theorem peak_choice (hb : b ∈ book g T) (hm : mixed g P F (letter g b)) :
    ∃ L M, usePlan L ∧ usePlan M ∧
      B.s (letter g b)*B.peak (letter g b) ≤ B.boundAt b L M+B.balancePeak b := by
  dsimp only [boundAt]
  have hh := (B.reserve_ok hb hm).2.2
  rcases (B.peak_zero (letter g b)).eq_or_lt with he|he
  · refine ⟨_,_,blank,blank,?_⟩
    rw [←he,mul_zero]
    exact add_nonneg (le_max_left ..) hh
  obtain ⟨J,hJ,hp⟩ := B.positive_peak he
  rw [hp]
  by_cases hc : chosenLast g P F h T J
  · have ht := (B.accepted hc)
    have hJ' : J ∈ activeSites g P F h T b := mem_filter.mpr ⟨hJ,hc⟩
    rw [active_site hb,mem_union] at hJ'
    rcases hJ' with h|h
    · refine ⟨_,_,blank,ht,le_trans (B.peak_face hb hm h) (add_le_add ?_ le_rfl)⟩
      apply le_max_of_le_right
      apply le_max_of_le_right
      apply le_max_of_le_right
      exact le_of_eq (ite_eq_left (show 0 < j₀ a b from card_pos.mpr ⟨J,h⟩)).symm
    refine ⟨_,_,ht,blank,le_trans (B.peak_early hb hm h) (add_le_add ?_ le_rfl)⟩
    apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_left
    exact le_of_eq (ite_eq_left (show 0 < e₀ a b from card_pos.mpr ⟨J,h⟩)).symm
  refine ⟨_,_,blank,blank,le_add_of_le_of_nonneg ?_ hh⟩
  have hu : 0 < u₀ a b := card_pos.mpr ⟨J,mem_filter.mpr ⟨hJ,hc⟩⟩
  rw [exposure,B.no_last hc]
  simp only [Price.idle,add_zero]
  apply le_max_of_le_right
  apply le_max_of_le_left
  exact le_of_eq (ite_eq_left hu).symm

end Brief
end
end R67.Era.Season.Scene
