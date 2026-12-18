import RP.SF85.MarketTotal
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


variable (a : Scene g P F h Y T)
def latePoint (r : Era V E) (U : Finset V) :=
  ∃ J,a.cap J<count g P F r J ∧ ∃ x ∈ g.important (a.pivot J), x∈U
def contactFee (r : Era V E) (U : Finset V) : ℚ := if a.latePoint r U then 1 else 0

omit [DecidableEq D] [Fintype E] in
theorem no_charge (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hi : a.early (word g U) J) (ho : ¬a.latePoint r U)
    (d : D) (hd : d ∈ a.pivot J) : word g U d=0 := by
  have he := a.early_at hr hu hi
  have hx (x) (hx : x ∈ g.important (a.pivot J)) : x ∉ U :=
    fun h => ho ⟨J,he,x,hx,h⟩
  obtain ⟨h1,h2⟩ := g.important_ends hd
  simp [word,Net.sig,Net.tag,hx _ h1,hx _ h2]

omit [DecidableEq D] [Fintype E] in
theorem contacts (r : Era V E) :
    ∑ U ∈ g.active r.old,a.contactFee r U*r.len ≤
      ∑ J, if a.cap J<count g P F r J then 2*a.cap J*r.len else 0 := by
  let I := univ.filter fun J => a.cap J<count g P F r J
  let X (J : Finset V) := (g.important (a.pivot J)).image (g.block r.old)
  have hn : (g.active r.old).filter (a.latePoint r) ⊆ I.biUnion X := by
    intro U hu
    obtain ⟨hu,J,hj,x,hx,hU⟩ := mem_filter.mp hu
    have hh := (g.eq_of_in_part (mem_filter.mp hu).1 x).mp hU
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_univ _,hj⟩,mem_image.mpr ⟨_,hx,hh.symm⟩⟩
  have hs : ((g.active r.old).filter (a.latePoint r)).card ≤ ∑ J ∈ I,2*a.cap J :=
    (card_le_card hn).trans (card_biUnion_le.trans (sum_le_sum (fun J _ =>
      card_image_le.trans ((g.important_bound _).trans (Nat.mul_le_mul_left 2 (a.basis J).length)))))
  have he : (((g.active r.old).filter (a.latePoint r)).card:ℚ) ≤ ∑ J ∈ I,2*(a.cap J:ℚ) := by
    exact_mod_cast hs
  simp only [contactFee,ite_mul,one_mul,zero_mul,←sum_filter,sum_const,nsmul_eq_mul,←sum_mul]
  exact mul_le_mul_of_nonneg_right he r.pos.le

omit [DecidableEq D] [Fintype E] in
theorem total_contacts : sumOver g T a.contactFee ≤ 2*tiny*g.bill F := by
  apply le_trans (sum_le_sum (fun r _ => a.contacts r))
  rw [sum_comm]
  have he (J) (r : Era V E) :
      (if a.cap J<count g P F r J then 2*(a.cap J:ℚ)*r.len else 0)=
      2*(if a.cap J<count g P F r J then (a.cap J:ℚ)*r.len else 0) := by
    split <;> ring
  simp only [he,←mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left a.small (by norm_num : (0:ℚ) ≤ 2)

def passes (J U : Finset V) :=
  0 < g.width (support F a.paths (a.pivot J)) (Net.tag U)

theorem safe_at (p₀ : Supply a cfg s₀ τ) (c : Policy g P F T)
    (ho : ¬a.latePoint r U) (he : a.cap J<count g P F r J)
    (hp : a.desks c J ⊆ a.pivot J) :
    ¬(p₀.ledger c).edgeCase J U := by
  rintro ⟨x,hx,h⟩
  refine ho ⟨J,he,x,?_,h⟩
  exact (union_subset_union (image_mono _ hp) (image_mono _ hp)) hx
end Scene
end Season
end Era
end
end R85
