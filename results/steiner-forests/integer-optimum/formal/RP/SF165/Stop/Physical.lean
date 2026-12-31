import RP.SF165.Stop.Rent
import RP.SF165.Stop.Scan
import RP.SF165.Stop.Restore

/-! Connect the deletion ledger to the same concrete physical forest,
including all vertices and real edge IDs. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v r : V} {p q d : V → ℚ} {w : E → ℚ} {a b t : ℚ}

namespace Body

theorem cut_path (hf : g.forest F) (hj : g.joins F A) (hr : r ∈ A)
    (ht : T ⊆ F) (hx : x ∈ A) (hy : y ∈ A) :
    g.walk (F \ T) x y ↔ Same (g.face F r) T x y :=
  ⟨fun hw => g.all_faces _ _ _ hw (Subset.refl _),
   fun hs => g.piece hf (hj _ hx _ hy) (hj _ hx _ hr) ht (fun _ hi _ => hi) hs⟩

theorem price (hf : g.forest F) (hj : g.joins F A) (hr : r ∈ A)
    (ht : T ⊆ F) (hp : ∀ v, 0 ≤ p v) :
    NetCost.rent g (F \ T) A p = Cut.price (g.face F r) T A p := by
  apply le_antisymm
  · apply NetCost.upper hp
    intro B hb hi
    exact Cut.lower hb (fun _ hx _ hy hh =>
      hi _ hx _ hy ((cut_path hf hj hr ht (hb hx) (hb hy)).mpr hh)) p
  apply Cut.upper
  intro B hb ha
  exact NetCost.lower hb (fun _ hx _ hy hh =>
    ha _ hx _ hy ((cut_path hf hj hr ht (hb hx) (hb hy)).mp hh)) p

def changed (g : Net V E D) (w : E → ℚ) : Net V E D :=
  {g with cost := fun i => max 0 (w i), nn := fun i => le_max_left 0 (w i)}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem changed_bill (g : Net V E D) (hw : ∀ i ∈ F, 0 ≤ w i) :
    (changed g w).bill F = ∑ i ∈ F, w i :=
  sum_congr rfl fun _ hi => max_eq_right (hw _ hi)

omit [Fintype V] [DecidableEq V] in
theorem restore (hr : R ⊆ F) (hw : ∀ i ∈ F, 0 ≤ w i ∧ w i ≤ g.cost i) :
    g.bill R - g.bill F ≤ (changed g w).bill R - (changed g w).bill F := by
  have hh : (changed g w).bill (F \ R) ≤ g.bill (F \ R) :=
    sum_le_sum fun i hi => max_le (g.nn _) (hw _ (mem_sdiff.mp hi).1).2
  linarith only [hh,g.bill_diff hr,(changed g w).bill_diff hr]

def tree (g : Net V E D) (F : Finset E) (A : Finset V) (p q : V → ℚ)
    (r : V) (w : E → ℚ) (u : Mesh) : Cut.Scan V E :=
  ⟨u,A,F,g.face F r,r,p,q,w⟩

structure Actual (g : Net V E D) (N : Finset E) (p : V → ℚ) (c : Cut.Scan V E) : Prop where
  price : c.p = p
  pnn : ∀ x, 0 ≤ p x
  legal : c.edges ⊆ N
  forest : g.forest c.edges
  tree : g.joins c.edges c.names
  side : c.side = g.face c.edges c.root
  cheaper : ∀ i ∈ c.edges, c.w i ≤ g.cost i
  sound : c.Sound

variable {c : Cut.Scan V E}

theorem Actual.read (h : Actual g N p c) (ht : T ⊆ c.edges)
    (hx : x ∈ c.names) (hy : y ∈ c.names) :
    g.walk (c.edges \ T) x y ↔ Same c.side T x y := by
  rw [h.side]
  exact cut_path h.forest h.tree h.sound.head ht hx hy

theorem Actual.total (h : Actual g N p c) (ht : T ⊆ c.edges) :
    NetCost.rent g (c.edges \ T) c.names p = Cut.price c.side T c.names p := by
  rw [h.side]
  exact Body.price h.forest h.tree h.sound.head ht h.pnn

theorem Actual.bounds (h : Actual g N p c) :
    ∀ e ∈ c.edges, 0 ≤ c.w e ∧ c.w e ≤ g.cost e :=
  fun _ he => ⟨h.sound.cost _ he,h.cheaper _ he⟩

end Body

end
end R65.Stop
