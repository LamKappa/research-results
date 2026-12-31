import RP.SF167.LightPaths
import RP.SF167.ExtremeEdges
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

variable {ι : Type} {N K L : Finset ι} {b t : ι} {r : ι → V} {y₀ m : ι → ℚ} {z c c' d' : ℚ}
variable {s : ι → V} {radius : ι → ℚ} {α : ℚ}


def rootPriority (x : V) := (Fintype.equivFin V x).val

structure ClosestRoot (H : Finset E) (U : Finset V) (x y : V) (Q : Finset E) : Prop where
  member : y ∈ U
  material : Q ⊆ H
  route : g.walk Q x y
  choice : ∀ v ∈ U, ∀ T ⊆ H, g.walk T x v →
    g.bill Q ≤ g.bill T ∧
    (g.bill T ≤ g.bill Q → rootPriority y ≤ rootPriority v)

variable {g}
omit [DecidableEq V] in
theorem ClosestRoot.unique (h : g.ClosestRoot H U x y Q) (h' : g.ClosestRoot H U x v T) :
    y=v := by
  have h1 := h.choice v h'.member _ h'.material h'.route
  have h2 := h'.choice y h.member _ h.material h.route
  exact (Fintype.equivFin V).injective (Fin.ext (le_antisymm (h1.2 h2.1) (h2.2 h1.1)))

variable (g)
omit [DecidableEq V] in
theorem closest_root (hh : g.nearRoot H U x c) :
    ∃ y Q, g.ClosestRoot H U x y Q ∧ g.forest Q ∧ Q=g.path Q x y ∧ g.bill Q ≤ c := by
  obtain ⟨v,hv,T,ht,hw,hc⟩ := hh
  let S := H.powerset.filter fun A => g.connectedTo A U x
  obtain ⟨M,hm,hmin⟩ := exists_min_image S g.bill
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr ht,v,hv,hw⟩⟩
  obtain ⟨hs,z,hz,h1⟩ := mem_filter.mp hm
  let J := U.filter fun y => g.shortIn H x y (g.bill M)
  obtain ⟨y,hy,hbest⟩ := exists_min_image J rootPriority
    ⟨z,mem_filter.mpr ⟨hz,M,mem_powerset.mp hs,h1,le_rfl⟩⟩
  obtain ⟨h2,Q,hq,h3,h4⟩ := mem_filter.mp hy
  obtain ⟨F,hf,h5,h6⟩ := g.forestify Q
  have h7 := h6 _ _ h3
  have hp := g.path_walk h5 h7
  have h8 := (g.path_sub F x y).trans hf
  have h9 := (g.bill_mono h8).trans h4
  have h10 : g.bill M ≤ g.bill T :=
    hmin T (mem_filter.mpr ⟨mem_powerset.mpr ht,v,hv,hw⟩)
  refine ⟨y,g.path F x y,⟨h2,h8.trans hq,hp,?_⟩,g.forest_sub h5 (g.path_sub _ _ _),
    (g.sub_path_eq h5 hp (g.path_sub _ _ _)).symm,h9.trans (h10.trans hc)⟩
  intro v hv R hr hw
  refine ⟨h9.trans (hmin R (mem_filter.mpr ⟨mem_powerset.mpr hr,_,hv,hw⟩)),?_⟩
  intro he
  exact hbest v (mem_filter.mpr ⟨hv,R,hr,hw,he.trans h9⟩)

variable {g}
omit [DecidableEq V] in
theorem ClosestRoot.suffix (h : g.ClosestRoot H U x y Q) (hf : g.forest Q)
    (hb : g.between Q x u y) : g.ClosestRoot H U u y (g.path Q u y) := by
  have h1 := g.between_walk hb
  have h2 := g.walk_trans (g.walk_symm h1) h.route
  refine ⟨h.member,(g.path_sub _ _ _).trans h.material,g.path_walk hf h2,?_⟩
  intro v hv T ht hw
  have hs := h.choice v hv (g.path Q x u ∪ T)
    (union_subset ((g.path_sub _ _ _).trans h.material) ht)
    (g.walk_trans (g.lift_walk (g.path_walk hf h1) subset_union_left)
      (g.lift_walk hw subset_union_right))
  have hp := (g.both_halves hf h.route hb).2.2
  have hu := g.bill_mono (union_subset (g.path_sub Q x u) (g.path_sub Q u y))
  rw [g.disjoint_bill hp] at hu
  have hh := g.union_le (g.path Q x u) T
  refine ⟨by linarith only [hs.1,hu,hh],fun he => hs.2 ?_⟩
  linarith only [he,hh,hu]

omit [DecidableEq V] in
theorem ClosestRoot.apart (h : g.ClosestRoot H U x y Q) (hf : g.forest Q)
    (hp : Q=g.path Q x y) (h' : g.ClosestRoot H U u v T) (ht : g.forest T)
    (hp' : T=g.path T u v) (hn : y≠v) : Disjoint Q T := by
  apply disjoint_left.mpr
  intro i hi hj
  have h1 := g.end_on hf h.route (hp.subset hi) (.inl rfl)
  have h2 := g.end_on ht h'.route (hp'.subset hj) (.inl rfl)
  exact hn ((h.suffix hf h1).unique (h'.suffix ht h2))

end
end R67.Net
