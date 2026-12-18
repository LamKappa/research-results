import RP.SF85.LPSize

/-! Vertex support for a sparse input with possibly enormous unused vertex IDs.
The program below never enumerates the ambient Fin n. -/
namespace R85.Input.Instance
open Finset

variable {n : ℕ} (a : Instance n)

def support : Finset (Fin n) :=
  (a.edges.map Edge.left ++ a.edges.map Edge.right ++
    a.needs.map Prod.fst ++ a.needs.map Prod.snd).toFinset

abbrev Point := ↥a.support

theorem support_card : a.support.card ≤ 2*(a.edges.length+a.needs.length) := by
  unfold support
  apply (List.toFinset_card_le _).trans
  simp only [List.length_append,List.length_map]
  omega

theorem point_count : Fintype.card a.Point ≤ 2*(a.edges.length+a.needs.length) :=
  (Fintype.card_coe _).le.trans a.support_card

theorem arc_members (i : a.ID) :
    (a.edges.get i).left ∈ a.support ∧ (a.edges.get i).right ∈ a.support := by
  have h : a.edges.get i ∈ a.edges := List.get_mem a.edges i
  unfold support
  simp only [List.mem_toFinset,List.mem_append]
  exact ⟨.inl (.inl (.inl (List.mem_map_of_mem h))),
    .inl (.inl (.inr (List.mem_map_of_mem h)))⟩

theorem need_members (i : a.Name) :
    (a.needs.get i).1 ∈ a.support ∧ (a.needs.get i).2 ∈ a.support := by
  have h : a.needs.get i ∈ a.needs := List.get_mem a.needs i
  unfold support
  simp only [List.mem_toFinset,List.mem_append]
  exact ⟨.inl (.inr (List.mem_map_of_mem h)),.inr (List.mem_map_of_mem h)⟩

def core : Net a.Point a.ID a.Name where
  data := ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
  ends i := (⟨(a.edges.get i).left,(a.arc_members i).1⟩,
    ⟨(a.edges.get i).right,(a.arc_members i).2⟩)
  ask i := (⟨(a.needs.get i).1,(a.need_members i).1⟩,⟨(a.needs.get i).2,(a.need_members i).2⟩)
  cost i := amount (a.edges.get i).num (a.edges.get i).pred
  nn _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def extend (l : a.Point → Bit) (v : Fin n) : Bit := if h : v ∈ a.support then l ⟨v,h⟩ else 0

theorem extend_val (l : a.Point → Bit) (v : a.Point) : a.extend l v.val = l v := by
  unfold extend
  rw [dite_eq_left v.property]

theorem same_walk (H : Finset a.ID) (u v : a.Point) :
    a.core.walk H u v ↔ a.graph.walk H u.val v.val := by
  rw [Net.walk_iff_cut,Net.walk_iff_cut]
  constructor
  · intro h l hl
    exact h (fun x => l x.val) (fun i hi => hl i hi)
  intro h l hl
  have hh : a.graph.closed H (a.extend l) := by
    intro i hi
    change a.extend l (a.core.ends i).1.val = a.extend l (a.core.ends i).2.val
    rw [extend_val,extend_val]
    exact hl i hi
  simpa only [extend_val] using h _ hh

theorem same_serves (H : Finset a.ID) : a.core.serves H ↔ a.graph.serves H :=
  forall_congr' fun d => a.same_walk H (a.core.ask d).1 (a.core.ask d).2

theorem same_possible : a.core.possible ↔ a.graph.possible := a.same_serves univ

theorem same_forest (H : Finset a.ID) : a.core.forest H ↔ a.graph.forest H :=
  forall_congr' fun i => forall_congr' fun _ =>
    not_congr (a.same_walk (H.erase i) (a.core.ends i).1 (a.core.ends i).2)

theorem same_bill (H : Finset a.ID) : a.core.bill H = a.graph.bill H := rfl

theorem same_opt (P : Finset a.ID) : a.core.opt P = a.graph.opt P := by
  by_cases h : a.graph.possible
  · have h' := a.same_possible.mpr h
    obtain ⟨F,hF,_,he⟩ := a.graph.opt_cert h P
    obtain ⟨G,hG,_,hf⟩ := a.core.opt_cert h' P
    exact le_antisymm
      ((a.core.opt_le (P:=P) (F:=F) ((a.same_serves _).mpr hF.1)).trans_eq he)
      ((a.graph.opt_le (P:=P) (F:=G) ((a.same_serves _).mp hG.1)).trans_eq hf)
  have h' : ¬a.core.possible := mt a.same_possible.mp h
  simp [Net.opt,h,h']


theorem same_sig (l : a.Point → Bit) : a.graph.sig (a.extend l) = a.core.sig l := by
  funext d
  change a.extend l (a.core.ask d).1.val - a.extend l (a.core.ask d).2.val = _
  rw [extend_val,extend_val]
  rfl

theorem same_cap (l : a.Point → Bit) : a.graph.cap (a.extend l) = a.core.cap l := by
  funext i
  have he : a.graph.jump (a.extend l) i = a.core.jump l i := by
    change a.extend l (a.core.ends i).1.val - a.extend l (a.core.ends i).2.val = _
    rw [extend_val,extend_val]
    rfl
  rw [Net.cap,Net.cap,he]

theorem same_ordinary : Solver.cutValues a.core = Solver.cutValues a.graph := by
  ext c
  constructor
  · rintro ⟨z,hn,hc,hv⟩
    exact ⟨z,hn,fun l h => hc (fun x => l x.val) h,hv⟩
  rintro ⟨z,hn,hc,hv⟩
  refine ⟨z,hn,?_,hv⟩
  intro l h
  rw [← same_cap]
  exact hc _ (by rw [same_sig];exact h)

theorem same_capacity {P : Finset a.ID} {x : a.ID → ℚ} :
    a.core.Covers P x ↔ a.graph.Covers P x := by
  constructor
  · intro h
    exact ⟨h.nn,fun l hc hd => h.cut (fun i => l i.val) hc hd⟩
  intro h
  refine ⟨h.nn,?_⟩
  intro l hc hd
  have hw : a.graph.closed P (a.extend l) := by
    intro i hi
    change a.extend l (a.core.ends i).1.val = a.extend l (a.core.ends i).2.val
    rw [extend_val,extend_val]
    exact hc i hi
  rw [← same_cap]
  exact h.cut _ hw (by rw [same_sig];exact hd)

end R85.Input.Instance

