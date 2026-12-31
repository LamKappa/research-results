import RP.SF165.Stop.Heavy
import RP.SF165.Stop.ApplyChannel

/-! A pair in distinct current cells has a complete real channel or
a qualifying virtual edge on its physical route. All earlier contacts
with a high enough original price remain accessible. -/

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

variable (h : Field g N F K p rank a t o w m)
include h

theorem contact (hw : g.walk (F ∪ K) x y) (he : e ∈ g.path (F ∪ K) x y)
    (_hu : U ∈ g.parts F) (he' : e ∈ g.partEdges F F U) :
    touches g F K U x ∧ touches g F K U y := by
  have hh := g.lift_walk (g.path_contact h.forest hw he).1 (g.path_sub ..)
  obtain ⟨hv,_⟩ := g.owners (Subset.refl _) he'
  exact ⟨⟨_,hv,g.walk_symm hh⟩,⟨_,hv,g.walk_symm (g.walk_trans hh hw)⟩⟩

theorem cross_local (hu : U ∈ g.parts F)
    (h₁ : touches g F K U x) (h₂ : touches g F K U y)
    (he : e ∈ g.path (F ∪ K) x y) (hi : e ∈ (sheet g F K p a w m U).cuts n) :
    ¬Same (sheet g F K p a w m U).side ((sheet g F K p a w m U).cuts n)
      (peg g F K U x) (peg g F K U y) := by
  intro hs
  let T := (sheet g F K p a w m U).cuts n
  have ht : T ⊆ g.partEdges F F U := live_sub _ _
  have hc := (projected_same h hu h₁ h₂ ht).mpr hs
  exact (g.in_path.mp he).2 (g.lift_walk hc fun _ hh =>
    mem_erase.mpr ⟨fun h' => (mem_sdiff.mp hh).2 (h'.symm ▸ hi),(mem_sdiff.mp hh).1⟩)

theorem real_channel (hu : U ∈ g.parts F) (hw : g.walk (F ∪ K) x y)
    (he : e ∈ g.path (F ∪ K) x y) (hi : e ∈ (sheet g F K p a w m U).cuts n)
    (hx : x ∈ liveAt p m n) (hy : y ∈ liveAt p m n)
    (ha : ∀ v ∈ A, m.time (n+1) ≤ p v) (S : Finset V) :
    ∃ T, NetCost.Channel (Body.changed g w) (F ∪ K) S A p x y (m.time (n+1)) T := by
  have ht : e ∈ g.partEdges F F U := (live_sub _ _) hi
  obtain ⟨h₁,h₂⟩ := contact h hw he hu ht
  have hb := cut_level h hu hi
  have hg (v : V) (hv : v ∈ liveAt p m n) (h₀ : touches g F K U v) :
      peg g F K U v ∈ (sheet g F K p a w m U).shown n :=
    Cut.Scan.shown_iff.mpr ⟨(access hu h₀).1,(m.rising (Nat.lt_succ_self _)).trans_le
      (projection_charge h₀ hu ((Mesh.crossing (h.heights _).1).mp (now.mp hv)) hb a)⟩
  obtain ⟨T,hT⟩ := Cut.Scan.channel (h.frozen hu).sound (hg _ hx h₁) (hg _ hy h₂)
    (cross_local h hu h₁ h₂ he hi)
  exact ⟨T,lifted_channel h hu h₁ h₂ hb ha hT⟩

theorem path_refund (hw : g.walk (F ∪ K) x y)
    (hx : x ∈ liveAt p m n) (hy : y ∈ liveAt p m n)
    (hn : ¬g.walk (pool g F K p a w m n) x y)
    (ha : ∀ v ∈ A, m.time (n+1) ≤ p v) (S : Finset V) :
    ∃ T, NetCost.Channel (Body.changed g w) (F ∪ K) S A p x y (m.time (n+1)) T := by
  have hd : ¬g.path (F ∪ K) x y ⊆ pool g F K p a w m n :=
    fun hu => hn (g.lift_walk (g.path_walk h.forest hw) hu)
  obtain ⟨i,hi,hnot⟩ := not_subset.mp hd
  rcases mem_union.mp (g.in_path.mp hi).1 with hr|hk
  · let U := g.block F (g.ends i).1
    have he : i ∈ (sheet g F K p a w m U).cuts n := by
      by_contra hn
      exact hnot (mem_union_left _ (mem_filter.mpr ⟨hr,hn⟩))
    exact real_channel h (g.mem_parts _ _) hw hi he hx hy ha S
  have he : m.time (n+1) ≤ g.cost i :=
    le_of_not_gt fun hl => hnot (mem_union_right _ (mem_filter.mpr ⟨hk,hl⟩))
  exact ⟨{i},expensive h hw hi hk he S A⟩

end Layer

end
end R65.Stop
