import RP.SF167.ScreenAll
namespace R67.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}

variable [Fintype E] {m : Setup} {b : ListOf D}
  {L₀ : Type} {G : Finset L₀} {root : L₀ → Finset D} {probes : L₀ → Finset (Mask D)}
  {bill : L₀ → Finset (Mask D) → ℚ}

def Underwritten (g : Net V E D) (P : Finset E) (h : History E) (m : Setup)
    (b : ListOf D) (u : Prices D) (A : Finset D) (S : Finset (Mask D))
    (B : Finset (Mask D) → ℚ) :=
  ∃ t : ℚ,∃ src : Net.Source (prepaid g P) b.packet A S (g.publicTime P h) m.C.lamp.M t,
     src.Earns u B

/-- Hidden owner groups and optional items are free to depend on the underlying
minimal comparison, while the public shelf used by the search stays fixed. -/
theorem Denied.groups [Nonempty V] (hd : Denied g P h m b u)
    (count : G.card ≤ m.b)
    (hroot : ∀ J ∈ G,(root J).card ≤ m.n)
    (hm : B ⊆ g.labels P h) (hr : Resolves (G.biUnion root) (B.biUnion (rights g P h)))
    (he : ∀ J ∈ G,probes J ⊆ b.enabled)
    (hx : ∀ J ∈ G,∀ i ∈ probes J,∀ d ∈ G.biUnion root,i d=0)
    (hs : (G : Set L₀).PairwiseDisjoint probes)
    (hv : ∀ J ∈ G,Underwritten g P h m b u (root J) (probes J) (bill J)) :
    ∃ I : L₀ → Finset (Mask D),(∀ J ∈ G,I J ⊆ probes J) ∧
       (∑ i ∈ B,u i) ≤ ∑ J ∈ G,bill J (I J) := by
  have hc : (G.biUnion root).card ≤ m.b*m.n :=
    (card_biUnion_le_card_mul _ _ _ hroot).trans (Nat.mul_le_mul_right _ count)
  have h₀ := hd _ _ hm hc hr
  have ha (J) (hJ : J ∈ G) :
      OfferRow (prepaid g P) b.packet u
        (checked (prepaid g P) b.packet (g.publicTime P h) m.C)
        (root J) (probes J) m.cap m.jobs (bill J) := by
    obtain ⟨t,src,ht⟩ := hv J hJ
    exact m.rows_ok src (hroot J hJ) ht
  exact sum_offers ha hs (fun J hJ i hi =>
     mem_filter.mpr ⟨he J hJ hi,hx J hJ i hi⟩) rfl count h₀

end
end R67.Parcel
