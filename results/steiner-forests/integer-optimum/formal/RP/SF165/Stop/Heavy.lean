import RP.SF165.Stop.AtLayer
import RP.SF165.Stop.Request

/-! An expensive virtual edge on a trial route is a direct refund.
Its deletion separates the two active sides and leaves no third piece. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

theorem binary (hf : g.forest F) (hw : g.walk F x y) (he : e ∈ g.path F x y)
    (hv : g.walk F x v) :
    g.walk (F \ {e}) x v ∨ g.walk (F \ {e}) y v := by
  have ht := singleton_subset_iff.mpr (g.in_path.mp he).1
  have hm : ¬(x ∈ g.face F x e ↔ y ∈ g.face F x e) := by
    intro h
    have hh := g.piece hf hw (g.walk_self _ _) ht
      (R:={e}) (fun _ h _ => h) (fun i hi => by rwa [mem_singleton.mp hi])
    rw [sdiff_singleton_eq_erase] at hh
    exact (g.in_path.mp he).2 hh
  rcases split_pick (R:=∅) (show Same (g.face F x) ∅ x y by simp [Same]) hm
    (show Same (g.face F x) ∅ v x by simp [Same]) with h|h
  · exact .inl (g.piece hf hv (g.walk_self _ _) ht (fun _ h _ => h) h.symm)
  exact .inr (g.piece hf (g.walk_trans (g.walk_symm hw) hv)
    (g.walk_symm hw) ht (fun _ h _ => h) h.symm)

variable (h : Field g N F K p rank a t o w m)
include h

theorem expensive (hw : g.walk (F ∪ K) x y) (he : e ∈ g.path (F ∪ K) x y)
    (hk : e ∈ K) (hd : b ≤ g.cost e) (S A : Finset V) :
    NetCost.Channel (Body.changed g w) (F ∪ K) S A p x y b {e} := by
  refine ⟨singleton_subset_iff.mpr he,fun _ _ hv => binary h.forest hw he hv,?_⟩
  intro B _ _ hv hx hy
  have hb : B=∅ := eq_empty_of_forall_notMem fun v hh =>
    (binary h.forest hw he (hv v hh)).elim (hx _ hh) (hy _ hh)
  rw [hb,sum_empty,add_zero,bill,sum_singleton]
  exact hd.trans ((h.temporary e hk).ge.trans (le_max_right _ _))

theorem no_internal (_hu : U ∈ g.parts F) (he : e ∈ g.partEdges F F U) :
    e ∉ external g F K U := by
  intro hh
  rcases mem_union.mp hh with h₁|h₂
  · exact (mem_sdiff.mp h₁).2 he
  exact disjoint_left.mp h.separate (g.owned_sub _ _ _ he) h₂

theorem cut_level (hu : U ∈ g.parts F) (he : e ∈ (sheet g F K p a w m U).cuts n) :
    m.time (n+1) ≤ peak p U := by
  have hx := (Cut.Scan.live_iff.mp (Cut.Scan.in_play (h.frozen hu).sound he)).2
  exact ((Mesh.crossing (i:=n) (h.heights _).1).mp hx).trans_eq (h.root hu).2

end Layer

end
end R65.Stop
