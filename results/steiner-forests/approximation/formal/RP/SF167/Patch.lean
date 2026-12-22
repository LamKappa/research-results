import RP.SF167.MixedTravel
import RP.SF167.WaveReserve
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}


structure Patch (V E : Type) where
  body : Finset E
  marks : Finset V
  legs : Finset (V × V)

namespace Patch
def blank (V E : Type) : Patch V E := ⟨∅,∅,∅⟩
def join (q z : Patch V E) : Patch V E :=
  ⟨q.body ∪ z.body,q.marks ∪ z.marks,q.legs ∪ z.legs⟩
def portion (q z : Patch V E) : Prop :=
  q.body ⊆ z.body ∧ q.marks ⊆ z.marks ∧ q.legs ⊆ z.legs
omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem self (q : Patch V E) : q.portion q := ⟨Subset.refl _,Subset.refl _,Subset.refl _⟩
omit [Fintype V] [Fintype E] in
theorem first (q z : Patch V E) : q.portion (q.join z) :=
  ⟨subset_union_left,subset_union_left,subset_union_left⟩
omit [Fintype V] [Fintype E] in
theorem second (q z : Patch V E) : z.portion (q.join z) :=
  ⟨subset_union_right,subset_union_right,subset_union_right⟩
end Patch

variable {q q' : Patch V E}

def charged (Q : Finset E) (Z : Finset ι) (r : ι → V) (y : ι → ℚ) (κ : ℚ) :=
  ∃ W : ι → Finset E,(∀ i ∈ Z, g.bill (W i) ≤ κ*y i ∧
    ∀ e ∈ W i,∀ x,g.edgeEnd e x → g.within x (r i) (κ*y i)) ∧ Q ⊆ Z.biUnion W

structure Fits (q : Patch V E) (Z : Finset ι) (r : ι → V) (y : ι → ℚ) (κ : ℚ) : Prop where
  size : q.marks.card ≤ 22*Z.card
  listed : Z.image r ⊆ q.marks
  serves : Parcel.Supplied g univ q.legs
  charged : g.charged q.body Z r y κ

def linkedUp (q : Patch V E) (Z : Finset ι) (r : ι → V) (U : Finset V) (t : ℚ) :=
  ∀ x ∈ g.sites q.body (Z.image r),g.ticketTo q.body q.marks q.legs U x t

omit [Fintype V] [DecidableEq ι] in
theorem fits_blank (r : ι → V) (y : ι → ℚ) (κ : ℚ) :
    g.Fits (Patch.blank V E) ∅ r y κ :=
  ⟨by simp [Patch.blank],by simp,by simp [Patch.blank,Parcel.Supplied],
    fun _ => ∅,by simp,empty_subset _⟩

variable {g}
omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem charged.join (h₁ : g.charged F Z₁ r y κ) (h₂ : g.charged G Z₂ r y κ)
    (hd : Disjoint Z₁ Z₂) : g.charged (F ∪ G) (Z₁ ∪ Z₂) r y κ := by
  obtain ⟨A,hA,hs⟩ := h₁
  obtain ⟨B,hB,ht⟩ := h₂
  let W (i : ι) := if i ∈ Z₁ then A i else B i
  refine ⟨W,?_,?_⟩
  · intro i hi
    unfold W
    split
    next h => exact hA _ h
    next h => exact hB _ ((mem_union.mp hi).resolve_left h)
  intro e he
  rcases mem_union.mp he with he|he
  · obtain ⟨i,hi,h⟩ := mem_biUnion.mp (hs he)
    exact mem_biUnion.mpr ⟨i,mem_union_left _ hi,by unfold W;rw [ite_eq_left hi];exact h⟩
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp (ht he)
  exact mem_biUnion.mpr ⟨i,mem_union_right _ hi,by
    unfold W;rw [ite_eq_right (disjoint_right.mp hd hi)];exact h⟩

omit [Fintype V] in
theorem Fits.join (h₁ : g.Fits q Z₁ r y κ) (h₂ : g.Fits q' Z₂ r y κ)
    (hd : Disjoint Z₁ Z₂) : g.Fits (q.join q') (Z₁ ∪ Z₂) r y κ := by
  refine ⟨?_,?_,fun _ h => (mem_union.mp h).elim (h₁.serves _) (h₂.serves _),
    h₁.charged.join h₂.charged hd⟩
  · rw [card_union_of_disjoint hd,Nat.mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add h₁.size h₂.size)
  rw [image_union]
  exact union_subset_union h₁.listed h₂.listed

omit [DecidableEq ι] in
theorem linkedUp.more (h : g.linkedUp q Z r U t) (hu : U ⊆ X) (ht : t ≤ d) :
    g.linkedUp q Z r X d :=
  fun _ h' => (h _ h').more (Subset.refl _) (Subset.refl _) (Subset.refl _) hu ht

end
end R67.Net
