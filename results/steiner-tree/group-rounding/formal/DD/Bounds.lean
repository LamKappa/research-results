import DD.Port
namespace DD.Twig
open KSum Finset
variable {V : Type} [DecidableEq V]
variable {R : ℝ} {U : Finset V} {t : BTree V}

omit [DecidableEq V] in
theorem cost_nonneg (ht : t.Nonneg) : 0 ≤ t.cost := by
  induction t with
  | tip v => exact le_rfl
  | fork v i l j r a b =>
    obtain ⟨hi,hl,hj,hr⟩ := ht
    exact add_nonneg (add_nonneg (add_nonneg (a hi) hl) (b hj)) hr

theorem opened (R : ℝ) (U : Finset V) (t : BTree V) :
    (table R U t).o ≤ t.cost := by
  induction t with
  | tip v => by_cases h : v ∈ U <;> simp [table,h,BTree.cost]
  | fork v i l j r a b =>
    simp only [table,Port.join,Port.edge,BTree.cost]
    linarith [min_le_right (table R U i).c ((table R U i).o + l),
      min_le_right (table R U j).c ((table R U j).o + r)]

theorem served (R : ℝ) (nt : ¬labels t ⊆ U) :
    (table R U t).s ≤ t.cost := by
  induction t with
  | tip v =>
    have h : v ∉ U := by simpa using nt
    simp [table,h,BTree.cost]
  | fork v i l j r a b =>
    simp only [table,Port.join,Port.edge,BTree.cost]
    by_cases h : labels i ⊆ U
    · have hn : ¬labels j ⊆ U := fun m => nt (by rw [labels_fork]; exact union_subset h m)
      refine (min_le_right ..).trans ?_
      linarith [b hn, opened R U i,min_le_right (table R U i).c ((table R U i).o + l)]
    · refine (min_le_left ..).trans ?_
      linarith [a h, opened R U j,min_le_right (table R U j).c ((table R U j).o + r)]

theorem missing (hr : 0 ≤ R) (ht : t.Nonneg) (all : labels t ⊆ U) :
    R ≤ (table R U t).c := by
  induction t with
  | tip v =>
    have h : v ∈ U := by simpa using all
    simp [table,h]
  | fork v i l j r a b =>
    obtain ⟨hi,hl,hj,hb⟩ := ht
    rw [labels_fork, union_subset_iff] at all
    have m := a hi all.1
    have n := b hj all.2
    have x := (lawful (U:=U) hr hi).edge hl
    have y := (lawful (U:=U) hr hj).edge hb
    apply le_min
    · exact m.trans (le_add_of_nonneg_right ((lawful hr hj).c0))
    · exact le_min ((m.trans x.2.2).trans (le_add_of_nonneg_right y.1))
        ((n.trans y.2.2).trans (le_add_of_nonneg_left x.1))

theorem none_missing (hr : 0 ≤ R) (ht : t.Nonneg) (dis : Disjoint (labels t) U) :
    (table R U t).c = 0 := by
  induction t with
  | tip v =>
    have h : v ∉ U := by simpa using dis
    simp [table,h]
  | fork v i l j r a b =>
    obtain ⟨hi,hl,hj,hb⟩ := ht
    rw [labels_fork, disjoint_union_left] at dis
    refine le_antisymm ?_ (((lawful hr hi).edge hl).join ((lawful hr hj).edge hb)).c0
    apply (min_le_left ..).trans
    change (table R U i).c + (table R U j).c ≤ 0
    rw [a hi dis.1, b hj dis.2, add_zero]

theorem ask_empty (hr : 0 ≤ R) (ht : t.Nonneg) {w : ℝ} (hw : 0 ≤ w) :
    ask R ∅ t w = 0 := by
  have a := none_missing (U:=∅) hr ht (by simp)
  exact le_antisymm ((min_le_left ..).trans a.le) ((lawful hr ht).edge hw).1

theorem ask_le (R : ℝ) (U : Finset V) (t : BTree V) (w : ℝ) :
    ask R U t w ≤ t.cost + w :=
  le_trans (min_le_right ..) (add_le_add (opened R U t) le_rfl)

theorem open_edge_of_all {w : ℝ} (hr : t.cost + w ≤ R) (hR : 0 ≤ R)
    (ht : t.Nonneg) (all : labels t ⊆ U) :
    ask R U t w = (table R U t).o + w :=
  min_eq_right ((add_le_add (opened R U t) le_rfl).trans (hr.trans (missing hR ht all)))

end DD.Twig
