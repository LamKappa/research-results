import Word3.RankColumnSetup

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam CellRam Scatter Collision Packed
variable {p k a b s w K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : Plan p J.dim a b}
variable {m u v : Store} {z : Frame J.dim (k+k)} {t t' : Column p k}

def entry (J : Job p k) (i : ℕ) (e : Dig p a) :=
  J.recordsBase + (i*p^a+(Numbering.labels p a e).val)*stride p k

def Filled (J : Job p k) (P : Plan p J.dim a b) (z : Frame J.dim (k+k))
    (t : Column p k) (m : Store) :=
  ∀ i : Fin (unique J.x.C).length, ∀ e : Dig p a,
    m (J.entry i.val e+col t) =
      ↑(outputValue (CellRam.row J.D P z ((unique J.x.C).get i) e) t)

theorem entry_span (e : Dig p a) (t : Column p k) (i : Fin (unique J.x.C).length) :
    J.recordsBase ≤ J.entry i.val e + col t ∧ J.entry i.val e + col t < J.work a := by
  have hi : i.val < J.targets := lt_of_lt_of_eq i.isLt J.lengths
  have hj := Partition.joint_bound hi (Numbering.labels p a e).isLt
  exact ⟨by unfold entry;omega,address_lt _ (col_lt t) hj⟩

theorem entry_distinct (J : Job p k) (e : Dig p a) (h : t' ≠ t) (i j : ℕ) :
    J.entry i e + col t' ≠ address J.recordsBase (stride p k) (col t) j := by
  intro he
  unfold entry address at he
  rw [Nat.add_assoc J.recordsBase _ (col t'),Nat.add_assoc J.recordsBase _ (col t)] at he
  have eq := (Partition.joint_unique (col_lt t') (col_lt t)).mp (Nat.add_left_cancel he)
  exact h (col_inj eq.2)

theorem Filled.protected (h : J.Filled P z t m) (keep : J.Protected a m u) :
    J.Filled P z t u := by
  intro i e
  have he := entry_span e t i
  exact (keep.cells _ he.1 he.2).trans (h i e)

theorem supplied.move (h : J.supplied P z K t m)
    (he : ∀ j, J.types ≤ j → u j = m j) :
    J.supplied P z K t u := by
  have hi : J.types ≤ J.work a := by unfold work recordsBase weights;omega
  cases t with
  | none => exact fun i => (he _ (by omega)).trans (h i)
  | some t => exact fun i hm e => (he _ (by omega)).trans (h i hm e)

theorem column_run (I : Store) (r : ℕ) (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (cache : J.Cache m) (pos : J.Offsets m)
    (ptr : J.Pointers a K m) (height : m (header k+24) = ↑(p^a))
    (source : J.supplied P z K t m) (safe : Word3.Ram.Fits w m) :
    ∃ out, Run I r s w (columnCode k t) m out (J.columnTime a) ∧ J.Filled P z t out ∧
      J.stored m out ∧ (J.typed z m → J.typed z out) ∧
      ∀ t' : Column p k, t' ≠ t → J.Filled P z t' m → J.Filled P z t' out := by
  have reg := cap.reg
  have ord := reg.order
  have hh := J.span_eq
  have he := reg.posEnd
  have hc := cap.all valid ha
  have hp₀ : J.targetPtr = J.positions + 2*J.n := rfl
  have hp₁ : J.targets ≤ J.n := (primaries_length _).trans valid.admissible.lengthC
  have hw : J.types+J.total = J.weights := rfl
  obtain ⟨u,ru,regs,fu⟩ := columnSetup_run I r valid cap ha cache ptr height t
  have src := (source.move (u := u) (fun _ hi => fu _ (by omega))).source valid cap ha
  let G := J.grid a K t
  have hn : 0 < G.n := Nat.pow_pos hp.out.pos
  have hbase : 22 ≤ G.base := by
    cases t <;> simp only [G,grid,Option.elim] <;> omega
  have hstep : G.step ≤ 1 := by cases t <;> simp [G,grid]
  have width : G.offset < G.width := col_lt t
  have room : J.recordsBase+(unique J.x.C).length*G.n*G.width = J.work a := by
    rw [J.lengths]
    rfl
  have data : Partition.data u J.targetPtr (unique J.x.C)
      (fun i => G.bias + primaryIndex J.x.C i) :=
    Partition.data_move pos.target (fun _ hi _ => fu _ (by omega))
  have hs : J.targetPtr+(unique J.x.C).length ≤ J.recordsBase := by rw [lengths];omega
  rw [← J.lengths] at regs
  obtain ⟨out,ro,values,guard⟩ := Grid.grid_run (G := G) I r reg.short
    (by omega) hs (by omega) hn hbase hstep width regs data src (ru.safe safe)
  have fixed : unchangedExcept m out J.recordsBase (J.work a) := by
    intro i hi hu
    exact ((guard.outside width) _ (by omega) (by omega)).trans (fu _ (by omega))
  refine ⟨_,run_lift (.seq ru ro) ?_,?_,fixed.stable reg (by omega),?_,?_⟩
  · change 188+((unique J.x.C).length*(p^a*105+130)+3)+1 = J.columnTime a
    rw [lengths,columnTime]
    omega
  · intro i e
    let z' := Numbering.labels p a e
    have h := values i z'.val z'.isLt
    rw [rawRead,dite_eq_left z'.isLt] at h
    have eq : (Numbering.labels p a).symm ⟨z'.val,z'.isLt⟩ = e :=
      (Numbering.labels p a).symm_apply_apply e
    rw [eq] at h
    exact h
  · intro h i
    exact (fixed _ (by omega) (by omega)).trans (h i)
  intro t' neq h i e
  have he := entry_span e t' i
  have same := guard (J.entry i.val e+col t') (by omega) (fun j _ => J.entry_distinct e neq i.val j)
  exact same.trans ((fu _ (by omega)).trans (h i e))

end Word3.Rank.Deploy.Job
