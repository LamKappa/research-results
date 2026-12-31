import RP.SF165.Stop.Field
import RP.SF165.Stop.Crop

/-! All component scans and the priority tie breaks use the same
physical block partition, the same prizes and the same exact mesh. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

def favorIndex (g : Net V E D) (F : Finset E) (a : Finset V → Crown V) (v : V) : ℕ :=
  if v = (a (g.block F v)).v then 2 else if v = (a (g.block F v)).j then 1 else 0

def preference [QCode V] (g : Net V E D) (F : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) := Cut.Preference.by_prize p (favorIndex g F a)

namespace Field
variable (h : Field g N F K p rank a t o w m)
include h

theorem frozen (hu : U ∈ g.parts F) :
    Body.Actual g N p (sheet g F K p a w m U) := by
  obtain ⟨J,hJ⟩ := h.cheap U hu
  let A := g.partEdges F F U
  have hs : A ⊆ F := g.owned_sub ..
  have htop := (h.root hu).2
  refine ⟨rfl,h.nn,hs.trans (subset_union_left.trans h.materials),h.local_tree U,
    g.owned_joins hu,rfl,fun _ he => (hJ.bounds _ he).2,?_⟩
  refine ⟨g.face_nested _ _,hJ.safe,(h.root hu).1,fun e _ => g.not_face A _ e,
    ?_,fun _ he => (hJ.bounds _ he).1,fun _ _ => h.heights _,h.raised U hu,
    fun _ he => h.aligns _ (hs he)⟩
  intro x hx
  change 0 ≤ p x ∧ p x ≤ analysis g F K p a U x ∧ analysis g F K p a U x ≤ p (a U).v
  rw [analysis,port,htop]
  refine ⟨h.nn _,le_trans (le_min (le_peak _ hx) (le_peak _ (g.block_self _ _)))
    (le_max_left _ _),max_le (min_le_left _ _) ?_⟩
  split
  · exact h.b_cap hu
  exact peak_nn ..

theorem repriced (hu : U ∈ g.parts F) :
    (sheet g F K p a w m U).noLoss g.cost := h.cheap _ hu

theorem discount (hi : i ∈ F) : 0 ≤ w i ∧ w i ≤ g.cost i := by
  obtain ⟨_,hh⟩ := h.cheap _ (g.mem_parts F (g.ends i).1)
  exact hh.bounds _ (mem_filter.mpr ⟨hi,rfl⟩)

theorem lower_price (hi : i ∈ F ∪ K) : 0 ≤ w i ∧ w i ≤ g.cost i := by
  rcases mem_union.mp hi with ha|hb
  · exact h.discount ha
  rw [h.temporary _ hb]
  exact ⟨g.nn _,le_rfl⟩

theorem master (hu : U ∈ g.parts F) :
    (a U).v ∈ U ∧ (∀ x ∈ U, p x ≤ p (a U).v) :=
  ⟨(h.root hu).1,fun _ hx => (le_peak p hx).trans_eq (h.root hu).2.symm⟩

theorem second_named (hu : U ∈ g.parts F) (hp : 0 < peak p U) :
    (a U).j ∈ U.erase (a U).v ∧ p (a U).j = (a U).b p U ∧
    (a U).u ∈ U.erase (a U).v ∧ 0 < p (a U).u :=
  let h₀ := (h.owners U hu).active hp
  ⟨h₀.1,h₀.2.1,h₀.2.2.1,h₀.2.2.2.2.1⟩

theorem second_pos (hu : U ∈ g.parts F) (hp : 0 < peak p U) :
    0 < p (a U).j := by
  obtain ⟨_,hj,hh,hu'⟩ := h.second_named hu hp
  rw [hj]
  exact hu'.trans_le (le_peak _ hh)

theorem grant (hu : U ∈ g.parts F) (hp : 0 < peak p U) :
    p (a U).j ≤ analysis g F K p a U (a U).u := by
  rw [(h.second_named hu hp).2.1,analysis,ite_eq_left rfl]
  exact le_max_right _ _

variable [QCode V]

theorem preferred (hu : U ∈ g.parts F) :
    (preference g F p a).best U (a U).v := by
  apply Cut.Preference.by_prize_best (h.master hu).1 (h.master hu).2
  intro v hv hn
  rw [favorIndex,favorIndex,← (g.eq_of_in_part hu v).mp hv,
    ← (g.eq_of_in_part hu _).mp (h.master hu).1,ite_eq_right hn,ite_eq_left rfl]
  split <;> decide

theorem runner (hu : U ∈ g.parts F) (hp : 0 < peak p U) :
    (preference g F p a).best (U.erase (a U).v) (a U).j := by
  obtain ⟨hj,he,_⟩ := h.second_named hu hp
  apply Cut.Preference.by_prize_best hj (fun _ hh => (le_peak _ hh).trans_eq he.symm)
  intro v hv hn
  rw [favorIndex,favorIndex,← (g.eq_of_in_part hu v).mp (mem_erase.mp hv).2,
      ← (g.eq_of_in_part hu _).mp (mem_erase.mp hj).2,ite_eq_right (mem_erase.mp hv).1,
      ite_eq_right hn,ite_eq_right (mem_erase.mp hj).1,ite_eq_left rfl]
  decide

theorem crop (hu : U ∈ g.parts F) (hp : 0 < peak p U) :
    Body.Crop g N p (sheet g F K p a w m U) (preference g F p a) (a U).j (live U p) := by
  have hv := (h.root hu).1
  have hj := (h.second_named hu hp).1
  exact ⟨h.frozen hu,h.repriced hu,Cut.Preference.by_prize_valid _ _ _,h.preferred hu,h.runner hu hp,
    mem_filter.mpr ⟨hv,hp.trans_eq (h.root hu).2.symm⟩,
    mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_filter.mpr ⟨(mem_erase.mp hj).2,h.second_pos hu hp⟩⟩,
    Subset.refl _,fun _ hv hn => False.elim (hn hv)⟩

end Field

end
end R65.Stop
