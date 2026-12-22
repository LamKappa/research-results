import RP.SF167.VisibleCut
namespace R67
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

def pendingFunds (J : Finset V) (I : Finset (Mask D)) (v : V) :=
  ∑ e ∈ tree g P F J \ a.inner J I, if g.edgeEnd e v then a.clipped J I e else 0

def purse (J : Finset V) (I : Finset (Mask D)) (H : Finset E) (v : V) :=
  2*(prepaid g P).supportCash H v + a.pendingFunds J I v

def frames (J : Finset V) (I : Finset (Mask D)) (H : Finset E) :=
  g.forest H ∧ H ⊆ P ∪ a.inner J I ∧ ∀ x y,g.walk (P ∪ a.inner J I) x y → g.walk H x y

omit [DecidableEq D] in
theorem frames_some (J : Finset V) (I : Finset (Mask D)) : ∃ H,a.frames J I H := by
  obtain ⟨H,hh,hf,hs⟩ := g.forestify (P ∪ a.inner J I)
  exact ⟨H,hf,hh,hs⟩

omit [DecidableEq D] in
theorem funded_end (J : Finset V) (I : Finset (Mask D)) (e : E) (v : V) :
    0 ≤ (if g.edgeEnd e v then a.clipped J I e else 0) := by
  split
  · exact a.clipped_nn ..
  · exact le_rfl

omit [DecidableEq D] in
theorem money_nn (J : Finset V) (I : Finset (Mask D)) (H : Finset E) (x : V) :
    0 ≤ a.purse J I H x := add_nonneg (mul_nonneg (by norm_num)
      ((prepaid g P).cash_nn ..)) (sum_nonneg fun e _ => a.funded_end J I e x)

omit [DecidableEq D] in
theorem actual_floor (J : Finset V) (I : Finset (Mask D)) (H : Finset E) (x : V) :
    2*(prepaid g P).supportCash H x ≤ a.purse J I H x :=
  le_add_of_nonneg_right (sum_nonneg fun e _ => a.funded_end J I e x)

omit [DecidableEq D] in
theorem long_claim (hv : g.edgeEnd e₁ x) (he : e₁ ∈ tree g P F J)
    (h₁ : e₁ ∉ a.inner J I) (H : Finset E) :
    a.clipped J I e₁ ≤ a.purse J I H x := by
  apply le_trans _ (show a.pendingFunds J I x ≤ a.purse J I H x from
    le_add_of_nonneg_left (mul_nonneg (by norm_num) ((prepaid g P).cash_nn H x)))
  have hx := single_le_sum (s:=tree g P F J \ a.inner J I)
    (fun e _ => a.funded_end J I e x) (mem_sdiff.mpr ⟨he,h₁⟩)
  rwa [ite_eq_left hv] at hx

omit [DecidableEq D] in
theorem pending_sum (J : Finset V) (I : Finset (Mask D)) :
    (∑ x,a.pendingFunds J I x) ≤ 2*∑ e ∈ tree g P F J \ a.inner J I, a.clipped J I e := by
  unfold pendingFunds
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (a.clipped_nn ..)
  have hsub : univ.filter (g.edgeEnd e) ⊆ {(g.ends e).1,(g.ends e).2} :=
    fun _ h => mem_insert.mpr ((mem_filter.mp h).2.imp_right mem_singleton.mpr)
  exact_mod_cast ((card_le_card hsub).trans (card_le_two ..))

omit [DecidableEq D] in
theorem bank (hf : a.frames J I H) :
    (∑ v,a.purse J I H v) ≤ 4*(∑ e ∈ tree g P F J,a.clipped J I e) := by
  have hs : H \ P ⊆ a.inner J I := fun _ h =>
    (mem_union.mp (hf.2.1 (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have he : g.bill (a.inner J I)=∑ e ∈ a.inner J I,a.clipped J I e :=
    sum_congr rfl fun _ h => (a.solid h).symm
  have hm := (after_price g P H).trans_le ((g.bill_mono hs).trans_eq he)
  have h₁ := sum_sdiff (f:=a.clipped J I) (show a.inner J I ⊆ tree g P F J from filter_subset ..)
  have h₂ := sum_nonneg (s:=tree g P F J \ a.inner J I) fun e _ => a.clipped_nn J I e
  unfold purse
  rw [sum_add_distrib,←mul_sum,Net.cash_sum]
  linarith only [hm,h₁,h₂,a.pending_sum J I]
end Docket
end Era
end
end R67
