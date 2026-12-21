import Word3.RankBatchShield

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam CellRam
variable {p k a s w K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m : Store}

structure Temporary (J : Job p k) (a K : ℕ) (m : Store) : Prop where
  types : m 14 = J.types
  weights : m 15 = J.weights
  cell : m 16 = J.recordsBase
  count : m 17 = J.cells a
  work : m 18 = J.work a
  site : m 19 = ↑(J.work a+K)

def layout (p k K : ℕ) : List Instr :=
  [.const 0 64,.bin 0 .add 24 0,.const 4 3,.bin 4 .mul 4 (header k+15),.bin 0 .add 0 4,
   .const 1 4,.bin 1 .mul 1 23,.bin 14 .add 0 1,
   .bin 15 .add 14 23,.bin 16 .add 15 23,.bin 17 .mul 33 (header k+24),
   .const 2 (stride p k),.bin 2 .mul 17 2,.bin 18 .add 16 2,.const 3 K,.bin 19 .add 18 3]

theorem Capacity.all (cap : J.Capacity s w K reserve) (valid : J.Valid) (ha : a ≤ J.h) :
    J.types ≤ J.weights ∧ J.weights ≤ J.recordsBase ∧
      J.recordsBase ≤ J.work a ∧ J.work a+K ≤ s ∧ J.cells a*stride p k ≤ s ∧
      J.cells a ≤ s ∧ J.work a+K+J.x.c*p^J.h ≤ s := by
  have hm := cap.matrix
  have hs := cap.size valid ha
  have ht := J.bounds a
  have hc : J.recordsBase + J.cells a * stride p k = J.work a := rfl
  have h₁ := Nat.le_mul_of_pos_right (J.cells a) (stride_pos p k)
  omega

set_option maxRecDepth 4096 in
theorem layout_run (I : Store) (r : ℕ) (valid : J.Valid) (cap : J.Capacity s w K reserve)
    (ha : a ≤ J.h) (cache : J.Cache m) (height : m (header k+24) = ↑(p^a)) :
    ∃ out, Run I r s w (block (layout p k K)) m out 273 ∧
      J.Temporary a K out ∧ ∀ i, (5 ≤ i ∧ i < 14) ∨ 22 ≤ i → out i = m i := by
  have ord := cap.reg.order
  have h₁ := cap.all valid ha
  have h₂ := cap.strideWord
  have h₃ := J.bounds a
  have hcount : m 33 = J.targets := cache.directory.cCount
  have hx : J.targets*p^a = J.cells a := rfl
  have ht : J.tmp+64+3*J.n+4*J.total = J.types := by unfold types originals;omega
  have hw : J.recordsBase + J.cells a * stride p k = J.work a := rfl
  let vs : List ℤ := [64,↑(J.tmp+64),3,↑(3*J.n),↑(J.tmp+64+3*J.n),
    4,↑(4*J.total),J.types,J.weights,J.recordsBase,J.cells a,
    stride p k,↑(J.cells a * stride p k),J.work a,K,↑(J.work a+K)]
  have ok : Ready I r s w m (layout p k K) vs := by
    simp only [layout,Ready,vs,Instr.value,Instr.access,Instr.dest,Op.eval,Ram.set,
      Nat.reduceEqDiff,↓reduceIte,show header k+15 ≠ 4 by omega,
      show header k+15 ≠ 0 by omega,show header k+24 ≠ 14 by omega,
      show header k+24 ≠ 15 by omega,show header k+24 ≠ 16 by omega,
      show header k+24 ≠ 4 by omega,show header k+24 ≠ 1 by omega,show header k+24 ≠ 0 by omega,
      cache.directory.scratch,cache.directory.stride,cache.saved.n,hcount,height,
      Int.natAbs_natCast,← Int.natCast_mul,← Int.natCast_add,hx,ht,hw,true_and,and_true]
    push_cast
    omega
  refine ⟨_,block_run ok,?_,fun _ hi => after_fixed (by simp [layout,Fixed];omega) _ _⟩
  constructor <;> rfl

end Word3.Rank.Deploy.Job
