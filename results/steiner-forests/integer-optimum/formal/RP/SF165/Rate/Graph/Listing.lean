import RP.SF165.Ledger.Charter
import RP.SF165.Rate.Graph.Income
import RP.SF165.Rate.Graph.Designation

/-! A single card on projected words. The base consists of the true
root and precisely those sponsor words whose projections are walls.
Every other public word in its span also receives its whole fee. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {X E D : Type} [DecidableEq X] [DecidableEq D]
  {F A : Finset E} {s : E → Mask D} {R : Finset D} {r e f : E}
  {G : Ends X ↥A} {h i j k : ↥A} {W : Submodule Bit (Mask D)}
  {p : Selection G h} {x y z : Mask D} {Ask : Mask D → Prop}

def isWall {M I : Type} [AddCommGroup M] (v : I → M) (h : I) (x : M) :=
  ∃ i,v i=x ∧ Buddy v h i

def sponsors (R : Finset D) (s : E → Mask D) (r : E)
    (A : Finset E) (h : ↥A) (sp : Finset (Mask D)) [Fintype D] :=
  insert (s r) (sp.filter (fun z => isWall (labels R s A) h (clip R z)))

def listing (G : Ends X ↥A) (R : Finset D) (s : E → Mask D) (h : ↥A)
    (W : Submodule Bit (Mask D)) (p : Selection G h) : Ledger.Card D where
  inside x := x ∈ W
  wall := isWall (labels R s A) h
  light x := 1-tariff G R s h x
  dark := down (labels R s A) h W
  row x := Cfg.portion * ordinaryExtra (labels R s A) h W x +
    (1-Cfg.portion) * jointExtra G (labels R s A) h W p x

theorem portion_range : 0 ≤ Cfg.portion ∧ Cfg.portion ≤ 1 := by norm_num [Cfg.portion]

theorem View.exposed (a : View F s R r A G h) (hx : Ledger.Card.exposed F s R x) :
    Actual (labels R s A) x := by
  obtain ⟨e,he,rfl⟩ := hx
  exact a.from_edge he

theorem View.written (a : View F s R r A G h) (hx : Ledger.Card.exposed F s R x)
    (hn : x ∉ W) : ∃ i,labels R s A i=x :=
  (a.exposed hx).resolve_left (fun he => hn (he.symm ▸ zero_mem _))

omit [DecidableEq D] in
theorem stable {u : Mask D} (hh : u ∈ W) (he : x+y=u) :
    x ∈ W ↔ y ∈ W := by
  have ht : x+y ∈ W := by rwa [he]
  constructor
  · intro hx
    have hm := W.add_mem hx ht
    rwa [add_self_cancel] at hm
  intro hy
  have hm := W.add_mem ht hy
  rwa [add_assoc,bits_add,add_zero] at hm

theorem View.published [Fintype D] (a : View F s R r A G h) (sp : Finset (Mask D)) :
    Base (labels R s A) R h (sponsors R s r A h sp) := by
  constructor
  · rw [a.anchor]
    exact row_mem (clip R) (mem_insert_self ..)
  intro z hz
  rcases mem_insert.mp hz with ht|ht
  · subst z
    exact ⟨h,mem_rim.mpr (.inl rfl),a.anchor⟩
  obtain ⟨i,hi,hm⟩ := (mem_filter.mp ht).2
  exact ⟨i,mem_rim.mpr (.inr hm),hi⟩

theorem sponsors_sub [Fintype D] {I sp : Finset (Mask D)}
    (R : Finset D) (A : Finset E) (h : ↥A) (hh : s r ∈ I) (hs : sp ⊆ I) :
    sponsors R s r A h sp ⊆ I := insert_subset hh ((filter_subset ..).trans hs)

end
end R65.Rate.Graph
