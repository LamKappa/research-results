import RP.SF167.ManyRoots
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}


def usersOf (Q : Finset E) (B : Finset V) (i : E) :=
  (B ×ˢ B).filter fun p => g.walk Q p.1 p.2 ∧ i ∈ g.path Q p.1 p.2

def labelsOf (Q : Finset E) (B : Finset V) := Q.image (g.usersOf Q B)
def strand (Q : Finset E) (B : Finset V) (W : Finset (V × V)) :=
  Q.filter fun i => g.usersOf Q B i=W

def coversEdges (Q : Finset E) (B : Finset V) := ∀ i ∈ Q, (g.usersOf Q B i).Nonempty

variable {W W' : Finset (V × V)}

omit [Fintype V] [DecidableEq V] in
theorem users_mem (hx : x ∈ B) (hy : y ∈ B) (hw : g.walk Q x y) :
    (x,y) ∈ g.usersOf Q B i ↔ i ∈ g.path Q x y := by
  simp only [usersOf,mem_filter,mem_product,hx,hy,hw,true_and]

def vertices (T : Finset E) :=
  T.image (fun e => (g.ends e).1) ∪ T.image (fun e => (g.ends e).2)


omit [Fintype V] [DecidableEq E] in
theorem mem_vertices :
    x ∈ g.vertices T ↔ ∃ e ∈ T, g.edgeEnd e x := by
  constructor
  · intro hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,he,hh⟩ := mem_image.mp h
      exact ⟨_,he,.inl hh.symm⟩
    obtain ⟨e,he,hh⟩ := mem_image.mp h
    exact ⟨_,he,.inr hh.symm⟩
  · rintro ⟨i,hi,he|he⟩
    · exact mem_union_left _ (mem_image.mpr ⟨i,hi,he.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨i,hi,he.symm⟩)


end
end R67.Net
