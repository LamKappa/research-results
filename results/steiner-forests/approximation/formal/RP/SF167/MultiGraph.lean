import RP.SF167.Pouches

/-! An attachment is performed on the *current* set of physical IDs.
The forest anchors persist throughout a column and never act as edges. -/
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}

def Known (g : Net V E D) (a : I → Pouch D) (F : Finset E) (i : I) :=
  ∀ j : Width,g.walk F (g.ask (a i j)).1 (g.ask (a i j)).2
def Pinned (g : Net V E D) (H : Finset V) (F : Finset E) (x : V) :=
  ∃ v ∈ H, g.walk F x v

structure Prefix (g : Net V E D) (a : I → Pouch D) (H : Finset V) where
  material : Finset E
  claims : Finset I
  serve : ∀ i ∈ claims, Known g a material i
  hold : ∀ i ∈ claims, Pinned g H material (g.ask (a i center)).1

variable {P Q R : Prefix g a H}

def groups (P : Prefix g a H) : ℕ := g.spread P.material H
def debit (u : I → ℚ) (P : Prefix g a H) : ℚ :=
  p*g.bill P.material - ∑ i ∈ P.claims, u i
def charge (u : I → ℚ) (P Q : Prefix g a H) := debit u Q - debit u P
def joinsPaid (P Q : Prefix g a H) : ℚ := (groups P:ℚ)-(groups Q:ℚ)

structure Advance (P Q : Prefix g a H) (S : Finset I) (x y : V) : Prop where
  sub : P.material ⊆ Q.material
  keep : P.claims ⊆ Q.claims
  only : Q.claims ⊆ P.claims ∪ S
  path : g.walk Q.material x y

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem Pinned.push (h : Pinned g H F x) (hw : g.walk G x y) (hsub : F ⊆ G) :
    Pinned g H G y := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,g.walk_trans (g.walk_symm hw) (g.lift_walk he hsub)⟩

omit [Fintype V] [DecidableEq V] in
theorem Advance.nil (P : Prefix g a H) (x : V) (S : Finset I) :
    Advance P P S x x := ⟨Subset.refl _,Subset.refl _,subset_union_left,g.walk_self _ _⟩

omit [Fintype V] [DecidableEq V] in
theorem Advance.pin (h : Advance P Q S x y) (hx : Pinned g H P.material x) :
    Pinned g H Q.material y := hx.push h.path h.sub

omit [Fintype V] [DecidableEq V] in
theorem Advance.next (h : Advance P Q S x y) (k : Advance Q R S y z) :
    Advance P R S x z := by
  refine ⟨h.sub.trans k.sub,h.keep.trans k.keep,
    k.only.trans (union_subset h.only subset_union_right),?_⟩
  exact g.walk_trans (g.lift_walk h.path k.sub) k.path

omit [Fintype V] [DecidableEq V] in
theorem Advance.allow (h : Advance P Q S x y) (hs : S ⊆ T) : Advance P Q T x y :=
  ⟨h.sub,h.keep,h.only.trans (union_subset_union (Subset.refl _) hs),h.path⟩

theorem Advance.less (h : Advance P Q S x y) : groups Q ≤ groups P :=
  g.spread_anti (fun _ _ _ _ hw => g.lift_walk hw h.sub)
theorem Advance.pay_nn (h : Advance P Q S x y) : 0 ≤ joinsPaid P Q :=
  sub_nonneg.mpr (by exact_mod_cast h.less)

/-- If two previously separate pinned vertices meet, an actual anchor
class disappears even if the vertices are not themselves anchors. -/
theorem Advance.merged (h : Advance P Q S x y) (hv : Pinned g H P.material v)
    (hw : Pinned g H P.material w) (hne : ¬ g.walk P.material v w)
    (hc : g.walk Q.material v w) : 1 ≤ joinsPaid P Q := by
  obtain ⟨z,hz,h1⟩ := hv
  obtain ⟨l,hl,h2⟩ := hw
  have hn : ¬ g.walk P.material z l := fun hh =>
    hne (g.walk_trans h1 (g.walk_trans hh (g.walk_symm h2)))
  have hq := g.walk_trans (g.lift_walk (g.walk_symm h1) h.sub)
    (g.walk_trans hc (g.lift_walk h2 h.sub))
  have hlt : groups Q + 1 ≤ groups P := g.spread_strict h.sub hz hl hn hq
  unfold joinsPaid
  have h' : (groups Q:ℚ) + 1 ≤ groups P := by exact_mod_cast hlt
  linarith only [h']
omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem charge_add (u : I → ℚ) (P Q R : Prefix g a H) :
    charge u P Q + charge u Q R = charge u P R := by unfold charge;ring
omit [DecidableEq I] in
theorem joins_add (P Q R : Prefix g a H) :
    joinsPaid P Q + joinsPaid Q R = joinsPaid P R := by unfold joinsPaid;ring

end
end R67.Parcel
