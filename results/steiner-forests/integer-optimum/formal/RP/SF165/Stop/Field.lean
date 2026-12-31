import RP.SF165.Stop.Board
import RP.SF165.Stop.Parts
import RP.SF165.Stop.Harvest

/-! A common exact mesh for every owner. Only the analysis lifts the
prizes at external ports and at the grantor. The edge prices in K and
all original prizes stay unchanged. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

def external (g : Net V E D) (F K : Finset E) (U : Finset V) :=
  (F \ g.partEdges F F U) ∪ K

def port (g : Net V E D) (F K : Finset E) (p : V → ℚ) (U : Finset V) (x : V) :=
  min (peak p U) (peak p (g.block (external g F K U) x))

def analysis (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (U : Finset V) (x : V) :=
  max (port g F K p U x) (if x = (a U).u then (a U).b p U else 0)

def sheet (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (U : Finset V) :=
  Body.tree g (g.partEdges F F U) U p (analysis g F K p a U) (a U).v w m

def charges (g : Net V E D) (F : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) :=
  ∀ U ∈ g.parts F, ∃ B, Cut.Cheap (g.face (g.partEdges F F U) (a U).v)
    (g.partEdges F F U) U p g.cost w B

structure Field (g : Net V E D) (N F K : Finset E) (p : V → ℚ)
    (rank : V → ℕ) (a : Finset V → Crown V) (t : ℚ) (o : Exposure)
    (w : E → ℚ) (m : Mesh) : Prop extends Board g N F K p rank a t o where
  cheap : charges g F p a w
  temporary : ∀ i ∈ K, w i = g.cost i
  aligns : ∀ i ∈ F, R67.OnGrid m.den (w i)
  tolls : ∀ i ∈ K, m.fits (w i)
  heights : ∀ v, m.fits (p v)
  raised : ∀ U ∈ g.parts F, ∀ v ∈ U, m.fits (analysis g F K p a U v)
  clip : ∀ U ∈ g.parts F, m.fits (a U).s
  lead : ∀ U ∈ g.parts F, m.fits (a U).lead

namespace Cut
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem Cheap.retag {s : E → Finset V} {c v : E → ℚ}
    (h : Cheap s F U p c w T) (hw : ∀ i ∈ F, w i = v i) :
    Cheap s F U p c v T := by
  have hg (R) (hr : R ⊆ F) : gain s U p v R = gain s U p w R := by
    rw [gain,gain,sum_congr rfl (fun _ hi => (hw _ (hr hi)).symm)]
  refine ⟨fun _ hr => (hg _ hr).trans_le (h.safe _ hr),?_,h.sub,
    (hg _ h.sub).trans h.tight,fun _ hi he => (hw _ hi).symm.trans (h.full _ hi he)⟩
  intro i hi
  rw [← hw _ hi]
  exact h.bounds _ hi
end Cut

theorem Board.prices (h : Board g N F K p rank a t o) :
    ∃ w, charges g F p a w ∧ ∀ i ∈ K, w i = g.cost i := by
  have hc (U : Finset V) := Cut.lowered (g.face_nested (g.partEdges F F U) (a U).v)
    (fun i _ => g.nn i) U p
  choose v T hv using hc
  let w := fun i => if i ∈ F then v (g.block F (g.ends i).1) i else g.cost i
  refine ⟨w,?_,?_⟩
  · intro U _
    refine ⟨T U,(hv U).retag ?_⟩
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    simp [w,hi',he]
  intro i hi
  exact ite_eq_right (disjoint_right.mp h.separate hi)

theorem Board.synchronized (h : Board g N F K p rank a t o) :
    ∃ w m, Field g N F K p rank a t o w m := by
  obtain ⟨w,hc,hw⟩ := h.prices
  let C := g.parts F
  let S := (F ∪ K).image w ∪ (univ.image p ∪
    (C.biUnion (fun U => U.image (analysis g F K p a U)) ∪
      (C.image fun U => (a U).s) ∪ (C.image fun U => (a U).lead)))
  obtain ⟨m,hm⟩ := Mesh.exists_mesh S
  refine ⟨w,m,h,hc,hw,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ hi => (hm _ (mem_union_left _ (mem_image_of_mem _ (mem_union_left _ hi)))).1
  · exact fun _ hi => hm _ (mem_union_left _ (mem_image_of_mem _ (mem_union_right _ hi)))
  · exact fun _ => hm _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
  · intro U hu v hv
    exact hm _ (mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨U,hu,mem_image_of_mem _ hv⟩)))))
  · exact fun _ hu => hm _ (mem_union_right _ (mem_union_right _
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hu)))))
  exact fun _ hu => hm _ (mem_union_right _ (mem_union_right _ (mem_union_right _
    (mem_image_of_mem _ hu))))

end
end R65.Stop
