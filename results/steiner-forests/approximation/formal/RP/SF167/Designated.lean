import RP.SF167.RankSupport
/-! The comparison may use a measurement of a bounded-dimensional space.
The public tests never need to know the owner or this choice of directions. -/
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

namespace Season.Scene
open Parcel Docket Sweep
variable [tune : Precision]
    {a : Scene g P F h Y T} {cfg : Setup} {Q : Partition V} {X : Finset (Mask D)}

variable {v : Mask D → ℚ} {e f : E} {b : Occ V E}

def edgeLabel (a : Scene g P F h Y T) (i : Mask D) :=
  ∃ e ∈ F, a.paths e=i
def markedTree (a : Scene g P F h Y T) (J : Finset V) :=
  chosenLast g P F h T J ∧ Pricing.priority g P h (finalMask g P F T J)=true ∧
    a.edgeLabel (finalMask g P F T J)
def sponsor (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (J : Finset V) (v : Mask D → ℚ) (i : Mask D) :=
  PairedSeat g P F T J i ∧ ε*age g P F T J ≤ g.publicTime P h i ∧ Price.floorV ≤ v i

def designated (a : Scene g P F h Y T) (v : Mask D → ℚ) (J : Finset V) :=
  (lastPool g P F T J).filter fun i =>
    let j := finalMask g P F T J-i
    j ∈ lastPool g P F T J ∧ a.edgeLabel i ∧ a.edgeLabel j ∧
    (sponsor g P F h T J v i ∨ sponsor g P F h T J v j)

omit [Fintype D] tune in
theorem complement (x y : Mask D) : x-(x-y)=y := sub_sub_cancel ..

theorem mate (hi : i ∈ a.designated v J) :
    finalMask g P F T J - i ∈ a.designated v J := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨h₂,?_⟩
  dsimp only
  rw [complement]
  exact ⟨h₁,h₄,h₃,h₅.symm⟩

theorem selected_pair (hi : i ∈ a.designated v J)
    (he : i+j=finalMask g P F T J) : j ∈ a.designated v J := by
  have h₀ := mate hi
  rwa [←he,add_comm,add_sub_cancel_right] at h₀

theorem pair_test (hi : i ∈ lastPool g P F T J) (hj : j ∈ lastPool g P F T J)
    (he : i+j=finalMask g P F T J) (h₁ : a.edgeLabel i) (h₂ : a.edgeLabel j)
    (ht : sponsor g P F h T J v i ∨ sponsor g P F h T J v j) : i ∈ a.designated v J := by
  refine mem_filter.mpr ⟨hi,?_⟩
  dsimp only
  rw [←he,add_comm,add_sub_cancel_right]
  exact ⟨hj,h₁,h₂,ht⟩

theorem covered_labels [DecidableEq D] (a : Scene g P F h Y T) (v : Mask D → ℚ)
    (he : a.paths e = finalMask g P F T J) :
    Guard.targets a.paths F e (a.designated v J) := by
  intro i hi
  have hn (z) (hz : z ∈ lastPool g P F T J) : z ≠ 0 := by
    obtain ⟨d,hd⟩ := Net.activeD_nonempty a.history (a.pool_basic hz).1
    intro ht
    exact (mem_filter.mp hd).2 (congrFun ht d)
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := mem_filter.mp hi
  rw [he]
  refine ⟨hn i h₁,?_,h₃,h₄⟩
  intro heq
  exact hn _ h₂ (sub_eq_zero.mpr heq.symm)

structure Upgrade (a : Scene g P F h Y T) (v : Mask D → ℚ) (J : Finset V)
    (R : Finset D) (b : Bid E D) : Prop where
  claim : b.claim=insert (finalMask g P F T J) (a.designated v J)
  cert : Bid.certified g P b
  sub : b.buy ⊆ support F a.paths R
  paired : ∀ i ∈ F, ∀ j ∈ F, a.paths i+a.paths j=finalMask g P F T J →
    i ∈ b.buy → j ∈ b.buy → a.paths i ∈ a.designated v J
  rank : dim (rows id b.claim) ≤ 3
  posted : b.claim ⊆ g.labels P h

structure Roots (a : Scene g P F h Y T) (v : Mask D → ℚ) where
  names : Finset V → Finset D
  includes : ∀ J,a.pivot J ⊆ names J
  size : ∀ J,(names J).card ≤ 25*a.cap J
  owner : ∀ J,∀ d ∈ names J,g.target P F d=J
  bid : Finset V → Bid E D
  special : ∀ J,a.markedTree J → Upgrade a v J (names J) (bid J)

theorem guarded [DecidableEq D] (a : Scene g P F h Y T) (v : Mask D → ℚ) : Nonempty (Roots a v) := by
  have ex (J : Finset V) : ∃ (R : Finset D) (b : Bid E D),
      a.pivot J ⊆ R ∧ R.card ≤ 25*a.cap J ∧ (∀ d ∈ R,g.target P F d=J) ∧
      (a.markedTree J → Upgrade a v J R b) := by
    by_cases hh : a.markedTree J
    · obtain ⟨h₀,_,e,he,hv⟩ := hh
      have hq := (qualified a.clock h₀).1
      obtain ⟨R,b,hR,hb,hu,hc,hf,hs,hp,hr,hb'⟩ := a.thin_support hq he hv
        (show a.designated v J ⊆ lastPool g P F T J from filter_subset ..)
        (a.covered_labels v hv)
      refine ⟨R,b,hR,hb,hu,fun _ => ⟨hc,hf,hs,?_,hr,hb'⟩⟩
      intro i hi j hj he' h₁ h₂
      obtain ⟨z,hz,heq|heq⟩ := hp i hi j hj he' h₁ h₂
      · exact heq.symm ▸ hz
      exact heq.symm ▸ mate hz
    exact ⟨_,⟨∅,∅,∅⟩,Subset.refl _,(a.basis J).length.trans
      (Nat.le_mul_of_pos_left _ (by decide)),(a.basis J).owns,fun h => (hh h).elim⟩
  choose R b h₀ h₁ h₂ h₃ using ex
  exact ⟨⟨R,h₀,h₁,h₂,b,h₃⟩⟩

end Season.Scene
end
end R67.Era
