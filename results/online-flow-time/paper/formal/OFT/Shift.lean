module

public import OFT.WitnessCut

/-! Common transition facts for the actual end of a service interval
and for the snapshot at its left endpoint after choosing the top. -/
@[expose] public section

noncomputable section
namespace OFT.Instance
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {I : Instance ι} {s v : State ι}
  {w : Pile ι} {i j y : ι} {u : ℝ}

/-- The administrative snapshot is used for counting only. A genuine
machine step has positive duration. -/
structure Shift (I : Instance ι) (s : State ι) (y : ι) (v : State ι) (w : Pile ι) : Prop where
  ok : I.OK s
  valid : I.OK v
  dt : s.t ≤ v.t
  releases : ∀ i, s.t < I.r i → v.t ≤ I.r i
  chosen : y ∈ I.live s
  endpt : v.x y ≤ ((I.board s).op y).stop
  service : ∀ i, v.x i = s.x i + inc (some y) (v.t-s.t) i
  active : w.active = I.live v
  apart : Disjoint w.P w.Q
  cls : w.c = (I.stack v).c
  stillP : w.P ⊆ ((I.stack s).press y).P
  stillC : ∀ i ∈ w.P, w.c i = (I.stack s).c i
  wait : ∀ i ∈ ((I.stack s).press y).Q, i ∈ w.Q ∧ w.c i = (I.stack s).c i
  newQ : ∀ i ∈ w.Q, i ∉ ((I.stack s).press y).Q → i = y ∨ s.t < I.r i
  agree : ∀ i ∈ w.active, I.r i ≤ s.t → i ∈ I.live s ∧ (I.stack s).c i ≤ w.c i

theorem OK.snapshot {β : ℕ} (hs : I.OK s) (m : (I.stack s).Move β y) :
    I.Shift s y s ((I.stack s).press y) := by
  have hm := m.mem
  rw [stack_active] at hm
  refine ⟨hs,hs,le_rfl,fun i h => h.le,hm,(hs.fit hm).hi.le,fun i => by simp,
    m.live.trans (stack_active ..),?_,rfl,Subset.rfl,fun _ _ => rfl,fun i hi => ⟨hi,rfl⟩,
    fun i hi hn => False.elim (hn hi),?_⟩
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨hn,hq⟩ := Pile.mem_press_Q.mp hj
    exact disjoint_left.mp (Board.apart _) ((Pile.mem_press_P.mp hi).resolve_left hn) hq
  · intro i hi _
    rw [m.live,stack_active] at hi;exact ⟨hi,le_rfl⟩

theorem Step.served (e : I.Step s (some y) u) (hy : y ∈ I.live (s.next (some y) u)) :
    (I.stack s).c y ≤ (I.stack (s.next (some y) u)).c y ∧
    (y ∈ (I.stack (s.next (some y) u)).P ↔
      (I.stack s).c y = (I.stack (s.next (some y) u)).c y) := by
  rw [mem_P,and_iff_right hy]
  have he : s.x y < (s.next (some y) u).x y := by
    simp only [State.next,inc_same]
    exact lt_add_of_pos_right _ (sub_pos.mpr e.lt)
  exact (e.ok.fit (e.active rfl)).after (I.pos y) he (e.remains rfl) (e.next_ok.fit hy)

theorem Step.still (e : I.Step s (some y) u) (hi : i ∈ I.live s) (hn : i ≠ y) :
    (I.stack (s.next (some y) u)).c i = (I.stack s).c i ∧
    (i ∈ (I.stack (s.next (some y) u)).P ↔ i ∈ (I.stack s).P) ∧
    (i ∈ (I.stack (s.next (some y) u)).Q ↔ i ∈ (I.stack s).Q) := by
  obtain ⟨hi',hop,hx⟩ := e.persists hi (by simp [Ne.symm hn])
  refine ⟨congrArg Cursor.cls hop,?_⟩
  simp only [mem_P,mem_Q,hi,hi',hop,hx,and_self]

theorem Step.old (e : I.Step s (some y) u) (hi : i ∈ I.live (s.next (some y) u))
    (hr : I.r i ≤ s.t) : i ∈ I.live s := by
  by_contra he
  have h := (e.newly_live hi he).1
  exact e.lt.not_ge (h.le.trans hr)

theorem Step.inP (e : I.Step s (some y) u) (hi : i ∈ (I.stack (s.next (some y) u)).P) :
    i ∈ ((I.stack s).press y).P ∧
    (I.stack (s.next (some y) u)).c i = (I.stack s).c i := by
  have hl := (mem_P.mp hi).1
  by_cases h : i = y
  · subst i;exact ⟨mem_insert_self ..,((e.served hl).2.mp hi).symm⟩
  by_cases ho : i ∈ I.live s
  · have hm := e.still ho h
    exact ⟨Pile.mem_press_P.mpr (Or.inr (hm.2.1.mp hi)),hm.1⟩
  · have he := e.next_ok.zero_Q hl (e.newly_live hl ho).2
    exact False.elim (disjoint_left.mp (Board.apart _) hi he)

theorem Step.shift (e : I.Step s (some y) u) :
    I.Shift s y (s.next (some y) u) (I.stack (s.next (some y) u)) := by
  refine ⟨e.ok,e.next_ok,e.lt.le,e.releases,e.active rfl,e.remains rfl,fun _ => rfl,
    stack_active ..,Board.apart _,rfl,fun _ hi => (e.inP hi).1,fun _ hi => (e.inP hi).2,
    ?_,?_,?_⟩
  · intro i hi
    obtain ⟨hne,hq⟩ := Pile.mem_press_Q.mp hi
    have he := e.still (mem_Q.mp hq).1 hne
    exact ⟨he.2.2.mpr hq,he.1⟩
  · intro i hi hn
    by_cases h : i = y
    · exact Or.inl h
    right
    by_contra! h'
    have he := e.still (e.old (mem_Q.mp hi).1 h') h
    exact hn (Pile.mem_press_Q.mpr ⟨h,he.2.2.mp hi⟩)
  · intro i hi hr
    rw [stack_active] at hi
    have h := e.old hi hr
    refine ⟨h,?_⟩
    by_cases he : i = y
    · subst i;exact (e.served hi).1
    · exact (e.still h he).1.ge

end OFT.Instance
