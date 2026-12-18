import RP.SF85.LineOrder
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}
def edgeEnd (e : E) (v : V) := v=(g.ends e).1 ∨ v=(g.ends e).2


omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem edge_move (hi : g.edgeEnd i x) (hh : l (g.ends i).1=l (g.ends i).2) :
    l x=l (g.ends i).1 := by
  rcases hi with rfl|rfl
  · rfl
  exact hh.symm

omit [Fintype V] [DecidableEq V] in
theorem end_on (hf : g.forest Q) (hw : g.walk Q a v)
    (hi : i ∈ g.path Q a v) (hx : g.edgeEnd i x) : g.between Q a x v := by
  obtain ⟨h1,h2⟩ := g.path_contact hf hw hi
  rcases hx with rfl|rfl
  · exact g.walk_symm h1
  exact g.walk_symm h2

theorem across_third (hf : g.forest Q) (hi : g.branch Q a i) (he : e ∈ Q)
    (hn : i ≠ e) (hx : g.edgeEnd i x) :
    x ∈ g.face Q a e ↔ g.face Q a i ⊆ g.face Q a e := by
  rw [← g.tip_desc hf hi he]
  apply tagged.mp
  have h1 := g.face_closed Q a e i (mem_erase.mpr ⟨hn,hi.1⟩)
  have h2 : g.edgeEnd i (g.tip Q a i) :=
    (g.tip_edge Q a i).elim (fun h => .inr h.2) (fun h => .inl h.2)
  exact (g.edge_move hx h1).trans (g.edge_move h2 h1).symm

theorem extreme_spans (hf : g.forest Q) (hw : g.walk Q a v)
    (hi : i ∈ g.path Q a v) (hj : j ∈ g.path Q a v) (he : e ∈ g.path Q a v)
    (h1 : (g.face Q a e).card ≤ (g.face Q a i).card)
    (h2 : (g.face Q a j).card ≤ (g.face Q a e).card)
    (hx : g.edgeEnd i x) (hy : g.edgeEnd j y)
    (hn : e ≠ i) (hn' : e ≠ j) : e ∈ g.path Q x y := by
  have hi' := g.path_origin hw hi
  have hj' := g.path_origin hw hj
  have he' := g.path_origin hw he
  have hw' := g.walk_trans (g.walk_symm (g.between_walk (g.end_on hf hw hi hx)))
    (g.between_walk (g.end_on hf hw hj hy))
  apply (g.test_path hf hw' (g.face_closed _ a _) (g.face_jump hf he'.1 he'.2)).mpr
  rw [Ne,tagged,g.across_third hf hi' he'.1 hn.symm hx,
    g.across_third hf hj' he'.1 hn'.symm hy]
  intro h
  have hs : g.face Q a j ⊆ g.face Q a e := by
    rcases g.face_chain Q a v j e hj he hw with hh|hh
    · exact hh
    exact (eq_of_subset_of_card_le hh h2).symm.subset
  exact hn (g.face_unique hf hi' (eq_of_subset_of_card_le (h.mpr hs) h1)).symm


end
end R85.Net

