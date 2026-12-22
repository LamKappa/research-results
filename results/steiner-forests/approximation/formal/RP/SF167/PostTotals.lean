import RP.SF167.FaceCash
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


def baseline (g : Net V E D) (P F : Finset E) (b : Occ V E) :=
  Price.a*((m₀ g P F b:ℚ)+2*(nc g P F b:ℚ))/(3*(nc g P F b:ℚ))
omit [Fintype E] [DecidableEq D] in
theorem principle (a : Scene g P F h Y T) (hn : standard a b) :
    (∑ J ∈ sites g P F b,principal a b J)=baseline g P F b := by
  have ht := sum_filter_add_sum_filter_not (sites g P F b) (low g P F b.1) (principal a b)
  rw [←ht]
  have h₁ : (∑ J ∈ smallSites g P F b,principal a b J) =
      (m₀ g P F b:ℚ)*(Price.a/(nc g P F b:ℚ)) := by
    rw [m₀,←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun J hJ => by
      rw [principal,ite_eq_left hn,ite_eq_left (mem_filter.mp hJ).2]
  have hc : (m₀ g P F b:ℚ)+↑((sites g P F b).filter
      (fun J => ¬low g P F b.1 J)).card=(nc g P F b:ℚ) := by
    exact_mod_cast card_filter_add_card_filter_not (s:=sites g P F b) (p:=low g P F b.1)
  have h₂ : (∑ J ∈ (sites g P F b).filter (fun J => ¬low g P F b.1 J),principal a b J)=
      ((nc g P F b:ℚ)-↑(m₀ g P F b))*(2*Price.a/(3*(nc g P F b:ℚ))) := by
    rw [show (nc g P F b:ℚ)-↑(m₀ g P F b) =
      ↑((sites g P F b).filter (fun J => ¬low g P F b.1 J)).card by linarith only [hc],
      ←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun J hJ => by
      rw [principal,ite_eq_left hn,ite_eq_right (mem_filter.mp hJ).2]
  unfold smallSites at h₁
  rw [h₁,h₂,baseline]
  ring

theorem sum_bonus (hb : b ∈ book g T) :
    (∑ J ∈ sites g P F b,B.bonusFor J b)=
      B.faceDue b+(if standard a b then B.earlyDue b else 0) := by
  have he : (∑ J ∈ sites g P F b,B.bonusFor J b)=
      ∑ J ∈ activeSites g P F h T b,B.bonusFor J b := by
    symm
    apply sum_subset (filter_subset ..)
    intro J hJ hn
    have hc : ¬chosenLast g P F h T J := fun ht => hn (mem_filter.mpr ⟨hJ,ht⟩)
    simp only [bonusFor,B.no_last hc,Price.idle,mul_zero,zero_div,ite_self]
  rw [he,active_site hb,sum_union diff_posts]
  congr 1
  · exact sum_congr rfl fun J hj => by rw [bonusFor,ite_eq_left (at_face.mp hj).2.1]
  have hh : (∑ J ∈ future g P F h T b,B.bonusFor J b) =
      ∑ J ∈ future g P F h T b,if standard a b then 2*(B.phase J).positive/3 else (0:ℚ) := by
    exact sum_congr rfl fun J hj => by
      rw [bonusFor,ite_eq_right (show ¬low g P F b.1 J from (after_face.mp hj).2.1.ne')]
  rw [hh]
  by_cases hv : standard a b <;> simp [hv,earlyDue]

theorem due_std (hb : b ∈ book g T) (hm : mixed g P F (letter g b)) (hn : standard a b) :
    B.claim b=baseline g P F b+B.faceDue b+B.earlyDue b := by
  rw [claim,ite_eq_left hm]
  change (∑ J ∈ sites g P F b,(principal a b J+B.bonusFor J b))=_
  rw [sum_add_distrib,principle a hn,B.sum_bonus hb,ite_eq_left hn,add_assoc]

theorem due_odd (hb : b ∈ book g T) (hm : mixed g P F (letter g b)) (hn : ¬standard a b) :
    B.claim b=B.faceDue b := by
  rw [claim,ite_eq_left hm]
  change (∑ J ∈ sites g P F b,(principal a b J+B.bonusFor J b))=_
  rw [sum_add_distrib,B.sum_bonus hb,ite_eq_right hn]
  simp [principal,hn]

theorem total_ready (hk : a.known (letter g b)) :
    B.ready (letter g b)=B.extraTime b+(u₀ a b:ℚ)*Price.d := by
  rw [ready,ite_eq_left hk]
  change (∑ J ∈ sites g P F b,(B.phase J).x)=_
  rw [←sum_filter_add_sum_filter_not (sites g P F b) (chosenLast g P F h T)
     (fun J => (B.phase J).x)]
  congr 1
  rw [u₀,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun J hj => by rw [B.no_last (mem_filter.mp hj).2];rfl

end Brief
end
end R67.Era.Season.Scene
