import Word3.RankColumnSweep

/-! Flatten the representative-by-label cells in the actual little-endian
label order. Empty target lists contribute no records. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Collision CellRam Packed
variable {p k a b : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m : Store}
variable {z : Frame J.dim (k+k)} {P : Plan p J.dim a b}

def table (J : Job p k) (P : Plan p J.dim a b) (z : Frame J.dim (k+k)) :=
  chunk J.D P z (unique J.x.C)

theorem table_length : (J.table P z).length = J.cells a := by
  rw [table,length_chunk,J.lengths]

theorem cell_get (targets : List ℤ) (i : Fin targets.length) (e : Dig p a) :
    (chunk J.D P z targets)[i.val*p^a+(Numbering.labels p a e).val]? =
      some (CellRam.row J.D P z (targets.get i) e) := by
  induction targets with
  | nil => exact i.elim0
  | cons x xs ih =>
    let A := Numbering.labels p a
    let r := A e
    have hlen : ((Numbering.order A).map (CellRam.row J.D P z x)).length = p^a := by
      rw [List.length_map,Numbering.order_size]
    rw [chunk,List.flatMap_cons]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.getElem?_append_left
        (by rw [hlen];exact r.isLt)]
      simp only [Numbering.order,List.getElem?_map,List.getElem?_eq_getElem
        (show (Numbering.labels p a e).val < (List.finRange (p^a)).length by simpa only [List.length_finRange] using r.isLt),
        List.getElem_finRange,Option.map_some]
      change some (CellRam.row J.D P z x (A.symm (A e))) = some (CellRam.row J.D P z x e)
      rw [A.symm_apply_apply]
    | succ i =>
      rw [Fin.val_succ,Nat.succ_mul,List.getElem?_append_right (by rw [hlen];omega),hlen,
        show i.val*p^a+p^a+(Numbering.labels p a e).val-p^a =
          i.val*p^a+(Numbering.labels p a e).val by omega]
      exact ih i

theorem table_holds (filled : ∀ t, J.Filled P z t m) :
    CellRam.holds m J.recordsBase (J.table P z) := by
  intro r
  have hn : 0 < p^a := Nat.pow_pos hp.out.pos
  have hl : (J.table P z).length = (unique J.x.C).length*p^a := length_chunk _ _ _ _
  let i : Fin (unique J.x.C).length :=
    ⟨r.val/p^a,(Nat.div_lt_iff_lt_mul hn).mpr (lt_of_lt_of_eq r.isLt hl)⟩
  let j : Fin (p^a) := ⟨r.val%p^a,Nat.mod_lt _ hn⟩
  let A := Numbering.labels p a
  let e := A.symm j
  have eq : i.val*p^a + (Numbering.labels p a e).val = r.val := by
    rw [show Numbering.labels p a e = j from A.apply_symm_apply j]
    exact Nat.div_add_mod' _ _
  have rowEq : (J.table P z).get r = CellRam.row J.D P z ((unique J.x.C).get i) e := by
    have h := cell_get (J := J) (P := P) (z := z) _ i e
    rw [eq, List.getElem?_eq_getElem
      (show r.val < (chunk J.D P z (unique J.x.C)).length from r.isLt)] at h
    exact Option.some.inj h
  have read (t : Column p k) := filled t i e
  unfold entry at read
  simp only [eq] at read
  rw [rowEq]
  exact ⟨read none,fun t => read (some t)⟩

theorem table_valid (v : J.Valid) : CellRam.valid (J.n^2+1) (J.table P z) := by
  intro r hr t
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
  exact (counts_le J.D v.sizes P z x e t).trans (Nat.le_succ _)

def cellBudget (J : Job p k) := J.n*p^J.h*CellRam.budget p k (J.n^2+1)

theorem table_bound (v : J.Valid) (ha : a ≤ J.h) :
    CellRam.result (J.table P z) ≤ J.cellBudget := by
  have h := table_valid (z := z) (P := P) v
  unfold CellRam.result
  apply le_trans (List.sum_le_length_nsmul _ (CellRam.budget p k (J.n^2+1)) ?_)
  · simp only [List.length_map,table_length,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (cells_le v ha)
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact histogram_le _ _ (h _ hx)

end Word3.Rank.Deploy.Job
