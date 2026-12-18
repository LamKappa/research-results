import RP.SF85.SeatSums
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

variable [Fintype E] [Nonempty V]
    {cfg : Setup} {b : ListOf D} {w' s' : Prices D}
    {f : Finset V → Era V E → Finset V → ℚ} {a} {τ : ℚ}

def full (a : Docket g P F h Y T) (τ : ℚ) (J : Finset V) :=
  (p+2*ε)*g.bill (tree g P F J)+(a.entries J).card*τ

structure CanUse (a : Docket g P F h Y T) (cfg : Setup) (b : ListOf D) : Prop where
  length : ∀ J,(a.roots J).card ≤ cfg.n
  separate : ∀ J,∀ i ∈ a.entries J,∀ d ∈ a.roots J,i d=0
  inside : ∀ J,a.entries J ⊆ b.enabled
  names : a.packet=b.packet
  radius : cfg.C.lamp.M=rangePrice

variable (huse : a.CanUse cfg b)
  (hd : Denied g P h cfg b (prizes g P h s' τ)) (hw : a.Covers w' s')
  (ht : 0 ≤ τ) (hb : ∀ J,a.under w' J f)

include huse hd hw ht hb
theorem CanUse.local_bound {Q : Finset (Finset V)}
    (hc : Q.card ≤ cfg.b)
    (hm : I ⊆ g.labels P h)
    (hr : Port.Resolves (Q.biUnion a.roots) (I.biUnion (rights g P h))) :
    (∑ i ∈ I,prizes g P h s' τ i)+(∑ J ∈ Q,sumOver g T (f J)) ≤ ∑ J ∈ Q,a.full τ J := by
  obtain ⟨chosen,hs,he⟩ := a.clearance huse.radius huse.names hd hc
    (fun J _ => huse.length J) (fun J _ => huse.separate J)
    hm hr (fun J _ => huse.inside J)
  apply le_trans (add_le_add he le_rfl)
  rw [add_comm,←sum_add_distrib]
  exact sum_le_sum fun _ hJ => owner_upper hw ht (hs _ hJ) (hb _)

omit huse hd hw ht hb [Fintype E] [Nonempty V] [DecidableEq D] in
theorem entries_cap (a : Docket g P F h Y T) :
    (∑ J,(a.entries J).card) ≤ (g.labels P h).card := by
  classical
  have H : (univ.biUnion a.entries) ⊆ g.labels P h :=
    biUnion_subset.mpr fun J _ => a.publicRow J
  rw [← card_biUnion (a.disjoint univ)]
  exact card_le_card H

/- A family of pairwise disjoint groups of owners. All root masks
are priced only once. Empty physical owners may form singleton groups. -/
omit huse hd hw ht hb in
structure Grouped (V : Type) [Fintype V] [DecidableEq V] (n : ℕ)
    (Q : Finset (Finset (Finset V))) : Prop where
  separate : (Q : Set (Finset (Finset V))).PairwiseDisjoint id
  whole : Q.biUnion id=univ
  small : ∀ S ∈ Q,S.card ≤ n

omit huse hd hw ht hb [Fintype E] [Nonempty V] [Fintype D] [DecidableEq D] [DecidableEq E] in
theorem Grouped.add {Q : Finset (Finset (Finset V))} {n : ℕ}
    (hg : Grouped V n Q) (v : Finset V → ℚ) :
    ∑ S ∈ Q,∑ J ∈ S,v J = ∑ J,v J := by
  have he := sum_biUnion (f:=v) hg.separate
  rw [hg.whole] at he
  exact he.symm

theorem CanUse.total {Q : Finset (Finset (Finset V))}
    {E₀ : Finset (Finset V) → Finset (Mask D)}
    (hg : Grouped V cfg.b Q)
    (hm : ∀ X ∈ Q,E₀ X ⊆ g.labels P h)
    (hr : ∀ X ∈ Q,Port.Resolves (X.biUnion a.roots) ((E₀ X).biUnion (rights g P h))) :
    (∑ i ∈ Q.biUnion E₀,s' i*g.publicTime P h i) +
      sumOver g T (fun r U => ∑ J,f J r U) ≤
        (p+2*ε)*g.bill F+2*(g.labels P h).card*τ := by
  have hc := sum_le_sum (s:=Q) fun X hX =>
    huse.local_bound hd hw ht hb (hg.small X hX) (hm X hX) (hr X hX)
  rw [sum_add_distrib,hg.add (fun J => sumOver g T (f J)),hg.add (a.full τ)] at hc
  have hv (Y : Finset (Finset (Finset V))) :
      (∑ i ∈ Y.biUnion E₀,prizes g P h s' τ i) ≤ ∑ X ∈ Y,∑ i ∈ E₀ X,prizes g P h s' τ i := by
    induction Y using Finset.induction_on with
    | empty => simp
    | @insert X Y hn ih =>
      rw [biUnion_insert,sum_insert hn]
      exact le_trans (le_add_of_nonneg_right (sum_nonneg
        (f:=prizes g P h s' τ) (s:=E₀ X ∩ Y.biUnion E₀) fun _ _ => le_max_left ..))
        (sum_union_inter.trans_le (add_le_add le_rfl ih))
  have hsize : (∑ J,((a.entries J).card:ℚ)) ≤ (g.labels P h).card := by
    rw [← Nat.cast_sum];exact Nat.cast_le.mpr (entries_cap a)
  have he : (Q.biUnion E₀).card ≤ (g.labels P h).card := card_le_card (biUnion_subset.mpr hm)
  have hp := prize_err g P h s' τ (Q.biUnion E₀)
  rw [total_all]
  simp only [full,sum_add_distrib,←sum_mul,←mul_sum,exact_trees] at hc
  linarith only [hc,hv Q,hp,mul_le_mul_of_nonneg_right hsize ht,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) ht]
end Docket
end Era
end
end R85
