import RP.SF167.Interior
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}


def atStrand (Q : Finset E) (B : Finset V) (W : Finset (V × V)) (x : V) :=
  ∃ e ∈ g.strand Q B W, g.edgeEnd e x

def strandAt (Q : Finset E) (B : Finset V) (x : V) :=
  if h : ∃ W, g.atStrand Q B W x then h.choose else ∅

theorem strand_at (B : Finset V) (hx : x ∈ g.vertices Q) :
    g.atStrand Q B (g.strandAt Q B x) x := by
  obtain ⟨e,he,hh⟩ := g.mem_vertices.mp hx
  have hn : ∃ W, g.atStrand Q B W x := ⟨_,e,mem_filter.mpr ⟨he,rfl⟩,hh⟩
  rw [strandAt,dite_eq_left hn]
  exact hn.choose_spec

omit [Fintype V] in
theorem at_label (h : g.atStrand Q B W x) : W ∈ g.labelsOf Q B := by
  obtain ⟨e,he,_⟩ := h
  exact mem_image.mpr ⟨_,mem_filter.mp he⟩

omit [Fintype V] in
theorem coarsen (hs : U ⊆ B) (h : g.atStrand Q B W x) :
    g.atStrand Q U (W ∩ (U ×ˢ U)) x := by
  have hh := g.strand_refine hs (g.at_label h)
  obtain ⟨e,he,hx⟩ := h
  exact ⟨e,hh.2 he,hx⟩

variable {g}
/-- Fixed endpoints on every fine strand, used for the final tasks.
They are original vertices even for zero-cost chains. -/
structure Posts (g : Net V E D) (Q : Finset E) (B : Finset V) where
  head : Finset (V × V) → V
  tail : Finset (V × V) → V
  ready : ∀ W ∈ g.labelsOf Q B, g.walk Q (head W) (tail W)
  line : ∀ W ∈ g.labelsOf Q B, g.strand Q B W = g.path Q (head W) (tail W)

variable (g)
theorem posts_exist [Nonempty V] (hf : g.forest Q) (hc : g.coversEdges Q B) :
    Nonempty (g.Posts Q B) := by
  have h (W) (hw : W ∈ g.labelsOf Q B) := (g.strand_line hf hc hw).2.1
  choose! x y h1 h2 using h
  exact ⟨x,y,h1,h2⟩

namespace Posts
variable {g} (st : g.Posts Q B)
def ends := (g.labelsOf Q B).image st.head ∪ (g.labelsOf Q B).image st.tail

omit [Fintype V] in
theorem size : st.ends.card ≤ 2*(g.labelsOf Q B).card :=
  (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)

omit [Fintype V] in
theorem onTop (hf : g.forest Q) (hx : g.atStrand Q B W x) :
    g.between Q (st.head W) x (st.tail W) := by
  have hw := g.at_label hx
  obtain ⟨i,hi,hx⟩ := hx
  rw [st.line W hw] at hi
  exact g.end_on hf (st.ready W hw) hi hx

omit [Fintype V] in
theorem start_stop (h : W ∈ g.labelsOf Q B) :
    st.head W ∈ st.ends ∧ st.tail W ∈ st.ends :=
  ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩

end Posts

end
end R67.Net
