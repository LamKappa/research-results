import RP.SF167.MappedWalk
import RP.SF167.Spine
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


def reaches (Q : Finset E) (c : ℚ) (x : V) :=
  ∃ y ∈ g.vertices Q, g.within x y c

def neighbor (Q : Finset E) (c : ℚ) (x : V) :=
  if x ∈ g.vertices Q then x else if h : g.reaches Q c x then h.choose else x

def nameAt (Q : Finset E) (c : ℚ) (x : V) :=
  g.block Q (g.neighbor Q c x)

def nearNames (Q : Finset E) := (g.vertices Q).image (g.block Q)

omit [Fintype V] in
theorem not_touched (hw : g.walk Q x y) (hn : x ∉ g.vertices Q) : x=y := by
  have hc : g.closed Q (tag {x}) := by
    intro i hi
    obtain ⟨h1,h2⟩ := g.vertices_pair hi
    have hu : (g.ends i).1≠x := fun he => hn (he ▸ h1)
    have hv : (g.ends i).2≠x := fun he => hn (he ▸ h2)
    simp [tag,hu,hv]
  exact (mem_singleton.mp ((tagged.mp (g.walk_const hw hc)).mp (mem_singleton_self x))).symm

omit [Fintype V] in
theorem to_neighbor (hc : 0 ≤ c) (hx : g.reaches Q c x) :
    g.neighbor Q c x ∈ g.vertices Q ∧ g.within x (g.neighbor Q c x) c := by
  unfold neighbor
  split
  next h => exact ⟨h,(g.within_self _).mono hc⟩
  exact hx.choose_spec

omit [Fintype V] in
theorem neighbor_far (hc : 0 ≤ c) (hx : ¬g.reaches Q c x) :
    g.neighbor Q c x=x ∧ x ∉ g.vertices Q := by
  have h1 : x ∉ g.vertices Q := fun h => hx ⟨_,h,(g.within_self _).mono hc⟩
  simp [neighbor,hx,h1]

theorem near_named (hc : 0 ≤ c) :
    g.nameAt Q c x ∈ g.nearNames Q ↔ g.reaches Q c x := by
  constructor
  · intro h
    obtain ⟨y,hy,hx⟩ := mem_image.mp h
    by_contra hn
    obtain ⟨he,h1⟩ := g.neighbor_far hc hn
    unfold nameAt at hx
    rw [he] at hx
    exact h1 ((g.not_touched (g.block_eq.mp hx.symm) h1).symm ▸ hy)
  exact fun h => mem_image_of_mem _ (g.to_neighbor hc h).1

theorem different_near (hc : 0 ≤ c) (he : g.nameAt Q c x=g.nameAt Q c y)
    (hn : x ≠ y) : g.reaches Q c x := by
  by_contra hx
  have hy : ¬g.reaches Q c y :=
    fun h => hx ((g.near_named hc).mp (he.symm ▸ (g.near_named hc).mpr h))
  obtain ⟨h1,h2⟩ := g.neighbor_far hc hx
  unfold nameAt at he
  rw [h1,(g.neighbor_far hc hy).1] at he
  exact hn (g.not_touched (g.block_eq.mp he) h2)

theorem name_collapse (c) (he : i ∈ Q) :
    g.nameAt Q c (g.ends i).1=g.nameAt Q c (g.ends i).2 := by
  obtain ⟨h1,h2⟩ := g.vertices_pair he
  simp only [nameAt,neighbor,ite_eq_left h1,ite_eq_left h2]
  exact g.block_eq.mpr (g.walk_edge he)

theorem name_count (hp : g.Principal A₀ Q) :
    (g.nearNames Q).card ≤ A₀.card := by
  let f : D → Finset V := fun d => g.block Q (g.ask d).1
  have hs : g.nearNames Q ⊆ A₀.image f := by
    intro W hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨i,hi,hx⟩ := g.mem_vertices.mp hx
    obtain ⟨d,hd,he⟩ := hp.each _ hi
    have hh := g.end_on hp.acyclic (hp.on _ hd) he hx
    exact mem_image.mpr ⟨d,hd,g.block_eq.mpr (g.between_walk hh)⟩
  exact (card_le_card hs).trans card_image_le

end
end R67.Net
