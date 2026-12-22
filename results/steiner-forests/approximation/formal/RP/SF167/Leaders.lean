import RP.SF167.Growth
import RP.SF167.RentStep
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}


def openPair (P : Finset E) (x y : V) : Prop :=
  (¬g.walk P x y) ∧ ∃ d, (g.ask d = (x,y) ∨ g.ask d = (y,x))
def pending (P : Finset E) (x : V) : Prop := ∃ y, g.openPair P x y

instance pendingDec (P : Finset E) (x : V) : Decidable (g.pending P x) := by
  letI := g.data.names
  unfold pending openPair
  infer_instance

omit [DecidableEq V] [Fintype V] in
theorem open_flip (h : g.openPair P x y) : g.openPair P y x := by
  obtain ⟨h,d,he⟩ := h
  exact ⟨fun h' => h (g.walk_symm h'),d,he.symm⟩

omit [DecidableEq V] [Fintype V] in
theorem open_unfinished {B : Finset E} (h : g.openPair P x y) (hc : g.serves B) : g.walk B x y := by
  obtain ⟨_,d,he⟩ := h
  have hh := hc d
  rcases he with he|he
  · simpa only [he] using hh
  · exact g.walk_symm (by simpa only [he] using hh)

omit [DecidableEq V] [Fintype V] in
theorem pending_down (hp : P ⊆ Q) (h : g.pending Q x) : g.pending P x := by
  obtain ⟨y,hn,hd⟩ := h
  exact ⟨y,fun hw => hn (g.lift_walk hw hp),hd⟩

theorem pending_active (h : g.pending P x) : g.block P x ∈ g.active P := by
  obtain ⟨y,hn,d,he⟩ := h
  refine mem_filter.mpr ⟨g.mem_parts _ _,?_⟩
  intro hh
  have htag := tagged.mp (sub_eq_zero.mp (show g.sig (tag (g.block P x)) d = 0 from congrFun hh d))
  have hym : y ∉ g.block P x := fun hy => hn (g.walk_symm (g.in_block.mp hy))
  rcases he with he|he <;> simp [he,hym,g.block_self] at htag

theorem active_pending (hu : U ∈ g.active P) : ∃ v ∈ U, g.pending P v := by
  have hne := g.active_need hu
  obtain ⟨d,hd⟩ : ∃ d, g.sig (tag U) d ≠ 0 := by
    by_contra! hn
    exact hne (funext hn)
  have hn : ¬g.walk P (g.ask d).1 (g.ask d).2 := fun hw =>
    hd (sub_eq_zero.mpr (g.walk_const hw (g.active_closed hu)))
  have hop : g.openPair P (g.ask d).1 (g.ask d).2 := ⟨hn,d,Or.inl rfl⟩
  by_cases hx : (g.ask d).1 ∈ U
  · exact ⟨_,hx,_,hop⟩
  by_cases hy : (g.ask d).2 ∈ U
  · exact ⟨_,hy,_,g.open_flip hop⟩
  exact False.elim (hd (sub_eq_zero.mpr (tagged.mpr (iff_of_false hx hy))))

structure Leaders (P : Finset E) (S : Finset V) : Prop where
  valid : ∀ v ∈ S, g.pending P v
  sep : g.independent P S
  full : ∀ v, g.pending P v → ∃ x ∈ S, g.walk P v x

theorem leaders_cover {B : Finset E} (h : g.Leaders P S) (hb : P ⊆ B) :
    S.image (g.block B) = g.awake P B := by
  ext U
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact g.awake_hit (g.pending_active (h.valid _ hx)) _
  · intro hu
    obtain ⟨hB,v,hv,hv'⟩ := mem_filter.mp hu
    obtain ⟨x,hx,hx'⟩ := g.active_pending hv'
    obtain ⟨y,hy,hy'⟩ := h.full _ hx'
    have be := g.block_eq.mpr (g.lift_walk (g.walk_trans (g.walk_symm hy') (g.in_block.mp hx)) hb)
    exact mem_image.mpr ⟨y,hy,be.trans ((g.eq_of_in_part hB _).mp hv).symm⟩

theorem leaders_card (h : g.Leaders P S) : S.card = (g.active P).card := by
  rw [← g.independent_card h.sep,g.leaders_cover h (Subset.refl _),g.awake_self]

theorem leaders_extend (h : ∀ v ∈ B, g.pending P v) (hi : g.independent P B) :
    ∃ S, g.Leaders P S ∧ B ⊆ S := by
  let f (S : Finset V) := B ⊆ S ∧ (∀ v ∈ S, g.pending P v) ∧ g.independent P S
  let Θ := (univ : Finset V).powerset.filter f
  have hb : B ∈ Θ := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),Subset.refl _,h,hi⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image Θ card ⟨_,hb⟩
  obtain ⟨hsub,h1,h2⟩ := (mem_filter.mp hs).2
  refine ⟨S,⟨h1,h2,?_⟩,hsub⟩
  intro v hv
  by_contra! hn
  have hnot : v ∉ S := fun hs' => hn _ hs' (g.walk_self _ _)
  have hplus : insert v S ∈ Θ := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      hsub.trans (subset_insert _ _),?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hh
      · exact hv
      · exact h1 _ hh
    · intro x hx y hy hh
      rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
      · rfl
      · exact False.elim (hn _ hy' hh)
      · exact False.elim (hn _ hx' (g.walk_symm hh))
      · exact h2 _ hx' _ hy' hh
  have hh := hm _ hplus
  rw [card_insert_of_notMem hnot] at hh
  omega

end
end R67.Net
