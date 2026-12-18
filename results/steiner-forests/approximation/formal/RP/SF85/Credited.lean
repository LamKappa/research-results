import RP.SF85.SharedWindow
import RP.SF85.ReachBooks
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

def post (a : Docket g P F h Y T) (J : Finset V) (I : Finset (Mask D)) :=
  (a.possible I J).choose

theorem posts (J : Finset V) (I : Finset (Mask D)) :
    a.transfers I J (a.post J I) := (a.possible I J).choose_spec

def cash (J : Finset V) (I : Finset (Mask D)) (i : Mask D) (e : E) :=
  if i ∈ a.entries J ∧ e ∈ tree g P F J then a.post J I i e else 0

theorem cash_nn (J : Finset V) (I : Finset (Mask D)) (i : Mask D) (e : E) :
    0 ≤ a.cash J I i e := by
  unfold cash
  split
  · exact (a.posts ..).nn ..
  exact le_rfl

theorem cash_le (J : Finset V) (I : Finset (Mask D)) (i : Mask D) (e : E) :
    a.cash J I i e ≤ a.post J I i e := by
  unfold cash
  split
  · exact le_rfl
  exact (a.posts ..).nn ..

theorem cash_full (hi : i ∈ a.entries J) (I : Finset (Mask D)) :
    ∑ e ∈ tree g P F J,a.cash J I i e = a.source I J i := by
  refine (sum_congr rfl (g:=a.post J I i) ?_).trans ((a.posts J I).full i hi)
  exact fun e he => ite_eq_left ⟨hi,he⟩

theorem cash_limit (hi : i ∈ a.entries J) (I : Finset (Mask D)) (H : Finset E) :
    Net.observed (a.cash J I) H i ≤ g.publicTime P h i := by
  have hv : ∑ e ∈ H,a.cash J I i e = ∑ e ∈ H ∩ tree g P F J,a.cash J I i e := by
    refine (sum_subset inter_subset_left ?_).symm
    intro e he hne
    exact ite_eq_right fun h => hne (mem_inter.mpr ⟨he,h.2⟩)
  have h₁ := a.publicRow _ hi
  exact hv.trans_le ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => a.cash_nn ..)).trans
    ((a.cash_full hi I).trans_le ((a.source_bounds I J h₁).2.trans
      (mul_le_of_le_one_left (g.public_nn ..)
        ((a.limit _ h₁).2.trans (by norm_num [R85.J]))))))

theorem demanded (hv : 0 < a.cash J I i e) :
    i ∈ a.entries J ∧ e ∈ tree g P F J ∧ 0 < a.post J I i e ∧
    ∃ r ∈ T,∃ U ∈ g.active r.old,word g U=i ∧ a.pertains I J r U := by
  unfold cash at hv
  split at hv
  next ht =>
    refine ⟨ht.1,ht.2,hv,?_⟩
    have hs : 0 < a.source I J i := by
      rw [← (a.posts J I).full i ht.1]
      exact hv.trans_le (single_le_sum (fun j _ => (a.posts J I).nn i j) ht.2)
    by_contra! hn
    have he : a.source I J i=0 := by
      apply sum_eq_zero
      intro r hr
      apply sum_eq_zero
      intro U hu
      apply mul_eq_zero_of_left
      dsimp only
      split
      next hx => exact ite_eq_right (hn r hr U hu hx)
      exact rfl
    exact hs.ne' he
  exact (lt_irrefl _ hv).elim

def rangePrice (_ : Unit := ()) : ℚ := window+(Sweep.reach:ℚ)
theorem range_pos : 0 < rangePrice := add_pos_of_pos_of_nonneg wide (Nat.cast_nonneg _)

theorem endpoint (hv : 0 < a.cash J I i e) (z : Net.Arm) :
    ∃ v, g.edgeEnd e v ∧ (prepaid g P).within (g.endsAt a.packet (i,z)) v
        (rangePrice*g.publicTime P h i) := by
  obtain ⟨hi,he,h0,_⟩ := a.demanded hv
  obtain ⟨_,x,v,hx,hv,_,hc⟩ := a.actual_edge (a.posts J I) hi he h0
  have he : ∃ b : Net.Arm,g.endsAt a.packet (i,b)=x := by
    rcases hx with hx|hx
    · exact ⟨(center,false),hx.symm⟩
    exact ⟨(center,true),hx.symm⟩
  obtain ⟨b,rfl⟩ := he
  exact ⟨v,hv,((a.localFee J i hi z b).trans hc).mono
    (by unfold rangePrice; rw [add_mul,add_comm])⟩

theorem return_to_base (hI : I ⊆ a.entries J) (hv : 0 < a.cash J I i e) (z : Net.Arm) :
    (prepaid g P).connectedTo (a.used J (insert i I))
      ((prepaid g P).important (a.roots J ∪ Pouch.collected a.packet I)) (g.endsAt a.packet (i,z)) := by
  obtain ⟨_,_,_,r,hr,U,hu,rfl,h₁⟩ := a.demanded hv
  have he := a.arrives hr hu h₁ z
  rw [wordsAt,inter_eq_left.mpr hI] at he
  exact he
end Docket
end Era
end
end R85
