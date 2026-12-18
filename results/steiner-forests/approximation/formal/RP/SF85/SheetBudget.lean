import RP.SF85.HandOff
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

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

variable [Fintype E]

omit [DecidableEq D] [Fintype E] in
theorem fund (J : Finset V) :
    ∑ i ∈ a.entries J,g.publicTime P h i ≤ g.bill (tree g P F J) := by
  let v : Mask D → ℚ := fun i => if i ∈ a.entries J then 1 else 0
  have he : (∑ i ∈ a.entries J,g.publicTime P h i) =
      sumOver g T (fun _ U => v (word g U)) := by
    rw [label_bill a.clock v]
    have eq : (g.labels P h).filter (fun i => i ∈ a.entries J) = a.entries J := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp (fun h => a.publicRow _ h))
    simp only [v,ite_mul,one_mul,zero_mul,←sum_filter,eq]
  rw [he]
  apply le_trans _ (residual_price a.clock a.history _)
  apply sums
  intro r hr U hu
  simp only [v]
  split
  next hv =>
    obtain ⟨e,he,h₀⟩ := a.touches hr hu (a.mark _ _ hv center)
    have hj : g.owner P F e=J :=
      (g.owned a.minimal a.routing (mem_filter.mp he).1 h₀).symm.trans
        (a.owner _ _ hv _ (a.mark _ _ hv center))
    have h1 : 0 < g.width (tree g P F J) (Net.tag U) := card_pos.mpr
      ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he).1,hj⟩,(mem_filter.mp he).2⟩⟩
    exact_mod_cast h1
  exact Nat.cast_nonneg _

omit [Fintype E] in
theorem local_cash (J : Finset V) (I : Finset (Mask D))
    (hI : I' ⊆ a.entries J) (e : E) (ht : 0 ≤ t)
    (hm : ∀ i ∈ I',g.publicTime P h i ≤ t) :
    ∑ i ∈ I',a.cash J I i e ≤ min ((prepaid g P).cost e) (rangePrice*t) := by
  by_cases he : e ∈ tree g P F J
  · refine (sum_le_sum fun i _ => a.cash_le J I i e).trans ?_
    have hn : e ∉ P := disjoint_right.mp (g.disjoint_minimal a.minimal) (tree_sub he)
    have hb₁ := a.bounded_all (a.posts J I) hI he
    have hb₂ := a.bounded_small (a.posts J I) hI he ht hm
    have h1 : p+ε ≤ 1 := by norm_num [p,ε]
    refine le_min ?_ (hb₂.trans ((mul_le_of_le_one_left (mul_nonneg wide.le ht) h1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) ht)))
    simp only [prepaid,ite_eq_right hn]
    linarith only [hb₁,(a.affordable I J e).2,mul_le_mul_of_nonneg_right h1 (g.nn e)]
  simp only [cash,he,and_false,ite_false,sum_const_zero]
  exact le_min ((prepaid g P).nn _) (mul_nonneg range_pos.le ht)

omit [DecidableEq D] [Fintype E] in
theorem direct (hi : i ∈ a.entries J) (l z : Net.Arm) :
    (prepaid g P).within (g.endsAt a.packet (i,l)) (g.endsAt a.packet (i,z))
      (rangePrice*g.publicTime P h i) :=
  (a.localFee J i hi _ _).mono (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left wide.le) (g.public_nn ..))

def cap (J : Finset V) := packSize*g.bill (tree g P F J)
def sheet (J : Finset V) :
    Net.Source (prepaid g P) a.packet (a.roots J) (a.entries J)
      (g.publicTime P h) rangePrice (cap (g:=g) (P:=P) (F:=F) J) where
  goods := a.used J
  mass := a.cash J
  positive _ hi := Net.exposure_iff.mpr (a.publicRow _ hi)
  scaled := mul_le_mul_of_nonneg_left (a.fund J) pack_pos.le
  grows hs := union_subset_union (Subset.refl _) (a.grow hs)
  cost I _ := (a.funds_cost J I).trans (le_mul_of_one_le_left (g.bill_nn _) pack_one)
  on _ hi := a.on_list hi
  direct _ hi := a.direct hi
  nonneg := a.cash_nn J
  allowance I _ hi H := a.cash_limit hi I H
  contact _ _ _ _ hm := a.endpoint hm
  returns _ hI _ _ _ hm := a.return_to_base hI hm
  cap I _ hi e _ := a.local_cash J I hi e

def bill (J : Finset V) (u : Mask D → ℚ) (I : Finset (Mask D)) :=
    p*g.bill (a.goods J I) - sumOver g T (a.claimCost I J) - (∑ i ∈ I,u i) +
      2*ε*g.bill (tree g P F J)

theorem earns (J : Finset V) (u : Mask D → ℚ) : (a.sheet J).Earns u (a.bill J u) := by
  intro I _ H
  have ht := a.settlement J I H
  have he := g.disjoint_bill (disjoint_sdiff_inter (a.goods J I) H)
  rw [sdiff_union_inter] at he
  have hx := congrArg (fun q : ℚ => p*q) he
  have hw := congrArg (fun q : ℚ => q*g.bill (tree g P F J)) prec_eq
  have hn := mul_nonneg eps_pos.le (g.bill_nn (tree g P F J))
  simp only [sheet,a.funded_inter,cap,bill] 
  linarith only [ht,hx,hw,hn]
end Docket
end Era
end
end R85
