import RP.SF167.ClosestRoot
import RP.SF167.TokensBack
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

def trunk (K : Finset E) (x : V) :=
  (show (g.block K x).Nonempty from ⟨_,g.block_self _ _⟩).choose

def streetRoot (K : Finset E) (e : E) := g.trunk K (g.ends e).1

omit [DecidableEq V] in
theorem trunk_here (K : Finset E) (x : V) : g.walk K x (g.trunk K x) :=
  g.walk_symm (g.in_block.mp (Classical.choose_spec (show (g.block K x).Nonempty from ⟨_,g.block_self _ _⟩)))

omit [DecidableEq V] in
theorem trunk_common (hw : g.walk K x y) : g.trunk K x=g.trunk K y := by
  unfold trunk
  congr 1
  rw [g.block_eq.mpr hw]

omit [DecidableEq V] in
theorem root_branch (hi : i ∈ K) : g.branch K (g.streetRoot K i) i :=
  ⟨hi,g.trunk_here ..⟩

omit [DecidableEq V] in
theorem same_root (hi : i ∈ g.path K x y) (hw : g.walk K x y) :
    g.streetRoot K i=g.trunk K x := g.trunk_common (g.path_origin hw hi).2

def toward (K : Finset E) (a : V) (x : V) := g.bill (g.path K a x)

structure Best (K : Finset E) (a : V) (A : Finset V) (x : V) : Prop where
  inside : x ∈ A
  high : ∀ y ∈ A,g.toward K a y ≤ g.toward K a x
  code : ∀ y ∈ A,g.toward K a x ≤ g.toward K a y → rootPriority y ≤ rootPriority x

omit [DecidableEq V] in
theorem best_some (K : Finset E) (a : V) (hn : A.Nonempty) :
    ∃ x,g.Best K a A x := by
  obtain ⟨x,hx,hm⟩ := exists_max_image A (g.toward K a) hn
  let Y := A.filter fun v => g.toward K a x ≤ g.toward K a v
  obtain ⟨y,hy,hc⟩ := exists_max_image Y rootPriority
    ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
  exact ⟨y,h₁,fun v hv => (hm v hv).trans h₂,fun v hv he =>
    hc v (mem_filter.mpr ⟨hv,h₂.trans he⟩)⟩

variable {g}
omit [DecidableEq V] in
theorem Best.inherits (h : g.Best K a A x) (hL : L ⊆ A) (hx : x ∈ L) :
    g.Best K a L x := ⟨hx,fun y hy => h.high y (hL hy),
      fun y hy => h.code y (hL hy)⟩

omit [DecidableEq V] in
theorem Best.unique (h : g.Best K a A x) (h' : g.Best K a A y) : x=y := by
  have h1 := h.code _ h'.inside (h'.high _ h.inside)
  have h2 := h'.code _ h.inside (h.high _ h'.inside)
  exact (Fintype.equivFin V).injective (Fin.ext (h2.antisymm h1))

variable (g)
def twig (K : Finset E) (e : E) :=
  let a := g.streetRoot K e
  if h : (g.face K a e).Nonempty then (g.best_some K a h).choose else a

theorem tip_award (hf : g.forest K) (he : g.branch K a e)
    (ha : g.trunk K a=a) :
    g.Best K a (g.face K a e) (g.twig K e) := by
  have hx : g.streetRoot K e=a := (g.trunk_common he.2).trans ha
  unfold twig
  simp only [hx]
  have hn : (g.face K a e).Nonempty := ⟨_,(g.entrance hf he).2⟩
  rw [dite_eq_left hn]
  exact (g.best_some _ _ hn).choose_spec

theorem interior_tip (hf : g.forest K) (he : g.branch K a e) (hw : x ∈ g.face K a e) :
    g.toward K a (g.tip K a e)+g.toward K (g.tip K a e) x = g.toward K a x := by
  have h0 := g.walk_symm (g.in_face.mp hw).1
  have hi := (g.face_path (g.in_face.mp hw).1).mp hw
  have hs := g.path_tip_sub hf h0 hi
  have h1 := g.walk_symm (g.heel_connected he).2
  unfold toward
  rw [g.path_delete hf h1 h0 hs,add_comm]
  exact sum_sdiff hs

theorem inherits_award (hf : g.forest K) (he : g.branch K a e)
    (ha : g.trunk K a=a) (hi : i ∈ g.path K (g.tip K a e) (g.twig K e)) :
    g.twig K i=g.twig K e := by
  have hb := g.tip_award hf he ha
  have hx := (g.in_face.mp hb.inside).1
  have hx' := g.walk_symm hx
  have h1 := g.walk_symm (g.heel_connected he).2
  have h0 := (g.face_path hx).mp hb.inside
  rw [g.path_delete hf h1 hx' (g.path_tip_sub hf hx' h0)] at hi
  obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
  have ho := g.path_origin hx' hi
  have hl := (g.face_path hx).mpr hi
  have hs : g.face K a i ⊆ g.face K a e := by
    rcases g.face_chain K a (g.twig K e) i e hi h0 hx' with h|h
    · exact h
    exact (hne ((g.in_tip hf he ho.1).mpr h)).elim
  exact (g.tip_award hf ho ha).unique (hb.inherits hs hl)
end
end R67.Net
