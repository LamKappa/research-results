import Word3.RankRecordGrid

/-! Score a valid coordinate frame and reuse the histogram buffer. -/
namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam CellRam
variable {p k a b c f s w K reserve j time r i : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m source origin I : Store}
variable {z : Frame J.dim (k+k)} {P : Plan p J.dim a (b+c)} {engine : Code}

def tableCode (p k : ℕ) [Fact p.Prime] : Code :=
  .seq (block [.copy 35 (header k+41),.copy 36 (header k+35)]) (CellRam.code p k)

theorem table_run (I : Store) (r : ℕ) (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (ptr : J.Pointers a K m) (filled : ∀ t, J.Filled P z t m) :
    ∃ out t, Run I r s w (tableCode p k) m out t ∧
      t ≤ CellRam.ticks p k (J.cells a) + 36 ∧
      out 0 = ↑(CellRam.result (J.table P z)) ∧ J.stored m out := by
  have ord := cap.reg.order
  have hh := J.span_eq
  have size := cap.all valid ha
  let ins : List Instr := [.copy 35 (header k+41),.copy 36 (header k+35)]
  let vs : List ℤ := [J.cells a,J.recordsBase]
  have ok : Ready I r s w m ins vs := by
    simp only [Ready,ins,vs,Instr.value,Instr.access,Instr.dest,Ram.set,ptr.cell,ptr.count,
      show header k+35 ≠ 35 by omega,↓reduceIte,Int.natAbs_natCast,true_and,and_true]
    omega
  let u := after m ins vs
  have fu (i) (hi : i < 35 ∨ 36 < i) : u i = m i :=
    after_fixed (by simp [Fixed,ins];omega) _ _
  have high := (cap.room valid ha).base
  have read : ∀ t, J.Filled P z t u := fun t i e =>
    (fu _ (by have := entry_span e t i;omega)).trans (filled t i e)
  have eq : (J.table P z).length = J.cells a := table_length
  have room := cap.room valid ha
  rw [← eq] at room
  obtain ⟨out,t,ro,co,answer,fo⟩ := CellRam.run I r _ (table_holds read)
    (table_valid valid) room (by rw [eq];rfl) rfl
  rw [eq] at co
  have fixed (i) (hi : (0 < i ∧ i < 35) ∨ 45 ≤ i) :=
    (fo i (by omega)).trans (fu i (by omega))
  exact ⟨_,_,.seq (block_run ok) ro,by simp;omega,answer,
    ⟨fun _ hi hu => fixed _ (by omega),fun _ hi => fixed _ (by unfold static at hi;omega)⟩,
    fun _ hi _ => fixed _ (by omega)⟩

def scoreFrame (p k : ℕ) [Fact p.Prime] (engine : Code) : Code :=
  .seq (typeBuild p k) <| .seq (scatterColumns k engine (columns p k)) (tableCode p k)

def framePrice (J : Job p k) (time : ℕ) :=
  J.typePrice + stride p k * J.columnPrice J.h time +
    CellRam.ticks p k (J.n*p^J.h) + 39

theorem columnPrice_le (J : Job p k) (time : ℕ) (ha : a ≤ J.h) :
    J.columnPrice a time ≤ J.columnPrice J.h time := by
  unfold columnPrice columnTime
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.out.pos ha)) _)) _) _) _

theorem scoreFrame_run (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (trial : J.Trial source origin f b c P m) (ptr : J.Pointers a K m)
    (hi : i < J.coordinates) (idx : m (header k+38) = i)
    (hz : asFrame (BinData.digits cap.reg.dim (k+k) i) = some z) (h6 : origin 6 = j)
    (emit : J.Emit source I r s w K engine time f j b c P) (safe : Word3.Ram.Fits w m) :
    ∃ out t, Run I r s w (scoreFrame p k engine) m out t ∧
      t ≤ J.framePrice time ∧ out 0 = ↑(CellRam.result (J.table P z)) ∧ J.stored m out := by
  have reg := cap.reg
  obtain ⟨u,ru,types,fu⟩ := typeBuild_run I r valid cap trial.fixed ptr ha idx hi hz
  have hu := fu.stable reg le_rfl
  obtain ⟨v,tv,rv,cv,hv,read⟩ := scatterColumns_run valid cap ha
    (trial.move valid reg (hu.shield reg)) (hu.ptr reg ptr) types (columns p k) h6 emit
    (ru.safe safe)
  have kept := hu.trans hv
  obtain ⟨out,to',ro,co,value,ho⟩ := table_run I r valid cap ha (kept.ptr reg ptr)
    (fun t => read t (Or.inl (columns_mem t)))
  rw [columns_length] at cv
  have price := Nat.mul_le_mul_left (stride p k) (J.columnPrice_le time ha)
  have take := Nat.mul_le_mul_right (CellRam.rate p k) (cells_le valid ha)
  refine ⟨_,_,.seq ru (.seq rv ro),?_,value,kept.trans ho⟩
  unfold framePrice CellRam.ticks at *
  omega

end Word3.Rank.Deploy.Job
