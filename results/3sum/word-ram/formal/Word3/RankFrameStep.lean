import Word3.RankFrameSum

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam
variable {p k a b c f s w K reserve j time r i l : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m source origin I : Store}
variable {P : Plan p J.dim a (b+c)} {engine : Code}

def attemptFrame (p k : ℕ) [Fact p.Prime] (engine : Code) : Code :=
  .seq (checkOrder k) (.test 55 (.atom (.const 0 0)) (scoreFrame p k engine))

theorem attemptFrame_run (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (trial : J.Trial source origin f b c P m) (ptr : J.Pointers a K m)
    (hi : i < J.coordinates) (idx : m (header k+38) = i) (h6 : origin 6 = j)
    (emit : J.Emit source I r s w K engine time f j b c P) (safe : Word3.Ram.Fits w m) :
    ∃ out t, Run I r s w (attemptFrame p k engine) m out t ∧
      t ≤ J.framePrice time + (k+k)*85 + 74 ∧ out 0 = ↑(J.itemC P i) ∧ J.stored m out := by
  have reg := cap.reg
  have ord := reg.order
  obtain ⟨u,ru,test,hu⟩ := checkOrder_run I r cap hi trial.fixed.directory.dimension idx
  by_cases hz : u 55 = 0
  · have r0 : Run I r s w (.atom (.const 0 0)) u (set u 0 0) 16 :=
      atom_value (i := .const 0 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
    have rb : Run I r s w (.test 55 (.atom (.const 0 0)) (scoreFrame p k engine))
        u (set u 0 0) 19 := .test (by omega) (by rw [ite_eq_left hz];exact r0)
    have zero : J.itemC P i = 0 := BinData.atOrdinal_none cap.reg.dim _ _
      (fun hs => test.mpr (BinData.frame_sorted.mpr hs) hz)
    refine ⟨_,_,.seq ru rb,by omega,by rw [zero];rfl,hu.trans ?_⟩
    exact ⟨⟨fun _ hi _ => set_ne _ _ (by omega),fun _ hi =>
      set_ne _ _ (by unfold static at hi;omega)⟩,fun _ hi _ => set_ne _ _ (by omega)⟩
  obtain ⟨z,he⟩ := test.mp hz
  have idx' := (hu.controls reg _ (by omega) (by omega)).trans idx
  obtain ⟨out,t,rr,cost,ans,fo⟩ := scoreFrame_run valid cap ha
    (trial.move valid reg (hu.shield reg)) (hu.ptr reg ptr) hi idx' he h6 emit (ru.safe safe)
  have rb : Run I r s w (.test 55 (.atom (.const 0 0)) (scoreFrame p k engine)) u out (t+3) :=
    .test (by omega) (by rw [ite_eq_right hz];exact rr)
  refine ⟨_,_,.seq ru rb,by omega,?_,hu.trans fo⟩
  rw [itemC,BinData.atOrdinal,he]
  exact ans

def advanceFrame (k : ℕ) : List Instr :=
  [.const 1 1,.bin (header k+38) .add (header k+38) 1,
   .bin (header k+39) .sub (header k+39) 1,.bin (header k+40) .add (header k+40) 0]

theorem advanceFrame_run (I : Store) (r : ℕ) (valid : J.Valid)
    (cap : J.Capacity s w K reserve) (ha : a ≤ J.h) (hi : i < J.coordinates)
    (hl : l ≤ J.coordinates) (tick : J.Tick i (l+1) (J.accrued P i) m)
    (ptr : J.Pointers a K m) (val : m 0 = ↑(J.itemC P i)) :
    ∃ out, Run I r s w (block (advanceFrame k)) m out 69 ∧
      J.shield m out ∧ J.Pointers a K out ∧ J.Tick (i+1) l (J.accrued P (i+1)) out := by
  have ord := cap.reg.order
  have steps := cap.steps
  have hw : J.accrued P (i+1) ≤ w := (accrued_le valid ha hi).trans cap.budget
  let vs : List ℤ := [1,↑(i+1),l,↑(J.accrued P (i+1))]
  have ok : Ready I r s w m (advanceFrame k) vs := by
    simp only [Ready,advanceFrame,vs,Instr.value,Instr.access,Instr.dest,Ram.set,Op.eval,
      Int.natAbs_natCast]
    simp [tick.frame,tick.leftRead,tick.score,val,accrued_succ]
    rw [accrued_succ] at hw
    omega
  refine ⟨_,block_run ok,fun _ hi => after_fixed (by simp [Fixed,advanceFrame];omega) _ _,
    ptr.move (fun _ hi hu he => after_fixed (by simp [Fixed,advanceFrame];omega) _ _),?_⟩
  constructor <;> simp [after,advanceFrame,vs,Instr.dest,Ram.set]

end Word3.Rank.Deploy.Job
