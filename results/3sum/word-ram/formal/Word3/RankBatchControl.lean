import Word3.RankBatchPointers

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam CellRam
variable {p k a s w K reserve : ℕ} [hp : Fact p.Prime] {J : Job p k} {m : Store}

def initialPowers (p k : ℕ) : Code :=
  .seq (block [.const 0 p,.copy 1 (header k+4)]) <|
  .seq powCount <|
  .seq (block [.copy 20 2,.copy 0 45,.const 1 (k+k : ℕ)]) powCount

theorem initialPowers_run (I : Store) (r : ℕ) (valid : J.Valid)
    (cap : J.Capacity s w K reserve)
    (height : m (header k+4) = J.h) (dim : m 45 = J.dim) :
    ∃ out, Run I r s w (initialPowers p k) m out ((J.h+(k+k))*37+164) ∧
      out 20 = ↑(p^J.h) ∧ out 2 = J.coordinates ∧
      ∀ i, i ≠ 20 → 5 ≤ i → out i = m i := by
  have ord := cap.reg.order
  have hk := valid.rank
  have hp' : p ≤ w := (Nat.le_self_pow (by omega : k+k ≠ 0) p).trans cap.pow
  have hh : J.h ≤ w := (Nat.lt_pow_self hp.out.one_lt (n := J.h)).le.trans cap.height
  have hk' : k+k ≤ w := (Nat.lt_pow_self hp.out.one_lt (n := k+k)).le.trans cap.pow
  let A : List Instr := [.const 0 p,.copy 1 (header k+4)]
  let av : List ℤ := [p,J.h]
  have ha : Ready I r s w m A av := by
    simp only [Ready,A,av,Instr.access,Instr.dest,Instr.value,Ram.set,
      show header k+4 ≠ 0 by omega,↓reduceIte,height,Int.natAbs_natCast,true_and,and_true]
    omega
  have ra := block_run ha
  let u := after m A av
  have fu (i) (hi : 5 ≤ i) : u i = m i :=
    after_fixed (by simp [A,Fixed];omega) _ _
  obtain ⟨v,rv,hv,fv⟩ := powCount_run (m := u) (s := s) I r (by omega)
    hp.out.pos hh cap.height rfl rfl
  have dim' := (fv 45 (by decide)).trans ((fu 45 (by decide)).trans dim)
  let B : List Instr := [.copy 20 2,.copy 0 45,.const 1 (k+k : ℕ)]
  let bv : List ℤ := [↑(p^J.h),J.dim,↑(k+k)]
  have hb : Ready I r s w v B bv := by
    have := cap.digit_limit
    have := cap.height
    simp only [Ready,B,bv,Instr.access,Instr.dest,Instr.value,Ram.set,
      Nat.reduceEqDiff,↓reduceIte,hv,dim',Int.natAbs_natCast,true_and,and_true]
    omega
  let z := after v B bv
  have fz (i) (hi : i ≠ 20) (hu : 5 ≤ i) : z i = v i :=
    after_fixed (by simp [B,Fixed];omega) _ _
  obtain ⟨out,ro,ho,fo⟩ := powCount_run (m := z) (s := s) I r (by omega)
    cap.reg.dim hk' cap.steps rfl rfl
  have run := Run.seq ra (Run.seq rv (Run.seq (block_run hb) ro))
  refine ⟨_,run_lift run ?_,fo 20 (by decide),ho,fun i hi hu =>
    (fo _ hu).trans ((fz _ hi hu).trans ((fv _ hu).trans (fu _ hu)))⟩
  simp [A,B]
  omega

def controlFields (k : ℕ) : List Instr :=
  [.copy (header k+33) 15,.copy (header k+34) 18,.copy (header k+35) 16,
   .copy (header k+36) 14,.copy (header k+37) 20,.const (header k+38) 0,
   .copy (header k+39) 2,.const (header k+40) 0,.copy (header k+41) 17,
   .copy (header k+42) 19]

set_option maxRecDepth 4096 in
theorem controlFields_run (I : Store) (r : ℕ) (valid : J.Valid)
    (cap : J.Capacity s w K reserve) (ha : a ≤ J.h)
    (temp : J.Temporary a K m) (height : m 20 = ↑(p^J.h)) (coords : m 2 = J.coordinates) :
    ∃ out, Run I r s w (block (controlFields k)) m out 171 ∧
      J.Pointers a K out ∧ J.Tick 0 J.coordinates 0 out ∧ J.shield m out := by
  have ord := cap.reg.order
  have hc := cap.steps
  have hh := cap.height
  have size := cap.all valid ha
  let vs : List ℤ := [J.weights,J.work a,J.recordsBase,J.types,↑(p^J.h),
    0,J.coordinates,0,J.cells a,↑(J.work a+K)]
  have ok : Ready I r s w m (controlFields k) vs := by
    simp only [Ready,controlFields,vs,Instr.access,Instr.dest,Instr.value,Ram.set,Int.natAbs_natCast]
    simp [height,coords,temp.weights,temp.work,temp.cell,temp.types,temp.count,temp.site]
    omega
  refine ⟨_,block_run ok,?_,?_,?_⟩
  · constructor <;> simp [after,controlFields,vs,Instr.dest,Ram.set]
  · constructor <;> simp [after,controlFields,vs,Instr.dest,Ram.set]
  exact fun _ hi => after_fixed (by simp [controlFields,Fixed];omega) _ _

end Word3.Rank.Deploy.Job
