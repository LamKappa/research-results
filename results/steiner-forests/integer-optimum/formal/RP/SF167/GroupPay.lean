import RP.SF167.SeatSums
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

omit [Fintype E] [Nonempty V] [DecidableEq D] in
theorem entries_cap (a : Docket g P F h Y T) :
    (∑ J,(a.entries J).card) ≤ (g.labels P h).card := by
  classical
  have H : (univ.biUnion a.entries) ⊆ g.labels P h :=
    biUnion_subset.mpr fun J _ => a.publicRow J
  rw [← card_biUnion (a.disjoint univ)]
  exact card_le_card H

/- A family of pairwise disjoint groups of owners. All root masks
are priced only once. Empty physical owners may form singleton groups. -/
structure Grouped (V : Type) [Fintype V] [DecidableEq V] (n : ℕ)
    (Q : Finset (Finset (Finset V))) : Prop where
  separate : (Q : Set (Finset (Finset V))).PairwiseDisjoint id
  whole : Q.biUnion id=univ
  small : ∀ S ∈ Q,S.card ≤ n

omit [Fintype E] [Nonempty V] [Fintype D] [DecidableEq D] [DecidableEq E] in
theorem Grouped.add {Q : Finset (Finset (Finset V))} {n : ℕ}
    (hg : Grouped V n Q) (v : Finset V → ℚ) :
    ∑ S ∈ Q,∑ J ∈ S,v J = ∑ J,v J := by
  have he := sum_biUnion (f:=v) hg.separate
  rw [hg.whole] at he
  exact he.symm

end Docket
end Era
end
end R67
