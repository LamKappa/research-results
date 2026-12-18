import RP.SF85.MarkedOwners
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


open Board

omit tune in
theorem scalar_split {q n m : ℕ} (hh : n+m≤q) :
    Rates.rho (2*q+1) m ≤ 1 ∧
    Rates.rho (2*q+1) m ≤ Wide.bonus (4*(1/(1+2*(n:ℚ))))/4 := by
  have hm : (n:ℚ)+m≤(q:ℚ) := by exact_mod_cast hh
  have hx : 1+2*(n:ℚ) ≤ (↑(2*q+1):ℚ)-2*m := by
    push_cast;linarith only [hm]
  have hp : (0:ℚ)<1+2*(n:ℚ) := by positivity
  have he := one_div_le_one_div_of_le hp hx
  have hz := one_div_le_one_div_of_le zero_lt_one (show (1:ℚ)≤1+2*(n:ℚ)
    from le_add_of_nonneg_right (by positivity))
  have hr : Rates.rho (2*q+1) m =
      (77/100)*(1/((↑(2*q+1):ℚ)-2*m))+23/100*(1/3) := by
    unfold Rates.rho Rates.ψ;ring
  rw [hr,Wide.bonus]
  constructor <;> linarith only [he,hz]

include a
theorem split_rate (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : g.width F (Net.tag U)=(owners g P F (word g U)).card)
    (hm : 2≤(owners g P F (word g U)).card) :
    Rates.rho (2*(owners g P F (word g U)).card+1) (amount2 g P F r (word g U)) ≤
      splitFee a (Net.tag U) := by
  have hv := scalar_split (a.how_many hr hu he)
  rw [splitFee,ite_eq_left (And.intro (hm.trans_eq he.symm) (a.matched hr hu he).1)]
  split
  · norm_num;exact hv.1
  exact hv.2

theorem pays_all (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (he : g.width F (Net.tag U)=(owners g P F (word g U)).card)
    (hm : 2≤(owners g P F (word g U)).card)
    (hj : J ∈ owners g P F (word g U)) (hs : supportAt g P F T r J)
    (hx : g.x P h (word g U) ≤ 1) (ho : word g U ∉ Badge.omitted g P h periods) :
    splitFee a (Net.tag U) = 1 := by
  obtain ⟨e,he',rfl⟩ := mem_image.mp (a.accounted hr hu hj)
  have hb := a.expanded hr (mem_filter.mpr ⟨hu,hj⟩) hs hx ho
  rw [a.field_at hr hu he he'] at hb
  rw [splitFee,ite_eq_left (And.intro (hm.trans_eq he.symm) (a.matched hr hu he).1),
    ite_eq_left (show ∃ e ∈ g.crossingSet F (Net.tag U),
      a.paths e ∈ Parcel.rights g P h (g.sig (Net.tag U)) from ⟨e,he',hb⟩)]
  norm_num

theorem two_credit [Fintype E] (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hd : (owners g P F (word g U)).card=2) (he : g.width F (Net.tag U)=2) :
    secondPart g P F (Net.tag U)=1 := by
  obtain ⟨J,K,hj,hk,hn⟩ := one_lt_card_iff.mp (show 1<(owners g P F (word g U)).card by omega)
  obtain ⟨d,hd,rfl⟩ := owner_iff.mp hj
  obtain ⟨d',hd',rfl⟩ := owner_iff.mp hk
  exact ite_eq_left (Net.mixed_pair a.minimal (a.locked hr hu) ⟨d,d',hd,hd',hn⟩ he)
end Scene

end Season
end Era
end
end R85
