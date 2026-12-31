import RP.SF167.SheetBudget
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

def parameters (n b : ℕ) : Setup := Setup.direct n b rangePrice
  (le_add_of_nonneg_left wide.le)

variable [Fintype E] {m : Setup} {b : ListOf D}
    {Q : Finset (Finset V)} {u : Mask D → ℚ} {B₀ : Finset (Mask D)}

theorem underwritten (hM : m.C.lamp.M=rangePrice) (hf : a.packet=b.packet)
    (u : Mask D → ℚ) (J : Finset V) :
    Underwritten g P h m b u (a.roots J) (a.entries J) (a.bill J u) := by
  unfold Underwritten
  rw [hM,←hf]
  exact ⟨_,a.sheet J,a.earns J u⟩

omit [DecidableEq D] [Fintype E] in
theorem disjoint (a : Docket g P F h Y T) (Q : Finset (Finset V)) :
    (Q : Set (Finset V)).PairwiseDisjoint a.entries := by
  intro J _ K _ hne
  apply disjoint_left.mpr
  intro i h₁ h₂
  have hx := a.mark J i h₁ center
  exact hne ((a.owner _ _ h₁ _ hx).symm.trans (a.owner _ _ h₂ _ hx))

omit [Fintype E] in
theorem avoids (ha : ∀ J ∈ Q,∀ i ∈ a.entries J,∀ d ∈ a.roots J,i d=0)
    (_hJ : J ∈ Q) (hi : i ∈ a.entries J) (hd : d ∈ Q.biUnion a.roots) : i d=0 := by
  obtain ⟨K,hk,hd⟩ := mem_biUnion.mp hd
  by_contra hn
  have he := (a.fixed K d hd).symm.trans (a.owner J i hi d hn)
  exact hn (ha K hk i (he.symm ▸ hi) d hd)

theorem clearance [Nonempty V] (hM : m.C.lamp.M=rangePrice) (hf : a.packet=b.packet)
    (hd : Denied g P h m b u)
    (hc : Q.card ≤ m.b) (h₀ : ∀ J ∈ Q,(a.roots J).card ≤ m.n)
    (ha : ∀ J ∈ Q,∀ i ∈ a.entries J,∀ d ∈ a.roots J,i d=0)
    (hm : B₀ ⊆ g.labels P h)
    (hr : Port.Resolves (Q.biUnion a.roots) (B₀.biUnion (rights g P h)))
    (he : ∀ J ∈ Q,a.entries J ⊆ b.enabled) :
    ∃ I : Finset V → Finset (Mask D),(∀ J ∈ Q,I J ⊆ a.entries J) ∧
       (∑ i ∈ B₀,u i) ≤ ∑ J ∈ Q,a.bill J u (I J) :=
  hd.groups hc h₀ hm hr he (fun _ hj _ hi _ hx => a.avoids ha hj hi hx) (a.disjoint Q)
    (fun J _ => a.underwritten hM hf u J)

theorem all_physical [QCode D] [QCode V] [Nonempty V]
    (hM : m.C.lamp.M=rangePrice) (hf : a.packet=b.packet)
    (hb : Law g P h b) (hn : b.near g P h m.C.lamp.M)
    (hu : ∀ i ∈ g.labels P h,0≤u i ∧ u i ≤ g.publicTime P h i)
    (hc : Q.card ≤ m.b) (h₀ : ∀ J ∈ Q,(a.roots J).card ≤ m.n)
    (ha : ∀ J ∈ Q,∀ i ∈ a.entries J,∀ d ∈ a.roots J,i d=0)
    (hm : B₀ ⊆ g.labels P h)
    (hr : Port.Resolves (Q.biUnion a.roots) (B₀.biUnion (rights g P h)))
    (he : ∀ J ∈ Q,a.entries J ⊆ b.enabled) :
    (∃ x,tryList g P h m b u=some x ∧ Sells g P h u x) ∨
    (tryList g P h m b u=none ∧
      ∃ I : Finset V → Finset (Mask D),(∀ J ∈ Q,I J ⊆ a.entries J) ∧
       (∑ i ∈ B₀,u i) ≤ ∑ J ∈ Q,
         (p*g.bill (a.goods J (I J)) - sumOver g T (a.claimCost (I J) J) -
          (∑ i ∈ I J,u i) + 2*ε*g.bill (tree g P F J))) := by
  cases hx : tryList g P h m b u with
  | some x => exact .inl ⟨x,rfl,first_sell a.history hb hx⟩
  | none =>
    have hd := no_sell hb hn (fun _ h => (hu _ h).2) (fun _ h => (hu _ h).1) hx
    exact .inr ⟨rfl,a.clearance hM hf hd hc h₀ ha hm hr he⟩
end Docket
end Era
end
end R67
