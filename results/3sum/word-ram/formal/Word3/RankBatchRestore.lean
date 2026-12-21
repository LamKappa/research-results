import Word3.RankBatchMirror

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition
variable {p k a s w value K reserve : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m u : Store}

theorem snapshot (I : Store) (r : ℕ) (cap : J.Capacity s w K reserve)
    (safe : Word3.Ram.Fits w m) (cache : J.Cache m) :
    ∃ out t, Run I r s w (mirrorCode k false) m out t ∧ t ≤ J.mirrorTime ∧
      J.Snap m out ∧ J.intact m out := by
  have ord := cap.reg.order
  obtain ⟨out,t,rr,cost,hcopy,hkeep⟩ := mirror_run I r cap false safe cache.inputs.1.matrixBase
    cache.directory.scratch
  have ok : J.intact m out :=
    ⟨hkeep.keep (by change 22 ≤ J.tmp;omega),fun _ hi =>
      hkeep.middle (by unfold static at hi;omega) (Or.inl (by
        unfold static at hi
        unfold toSide
        simp only [Bool.false_eq_true,↓reduceIte]
        omega))⟩
  exact ⟨_,_,rr,cost,⟨hcopy,ok.1,fun _ h _ => ok.2 _ h⟩,ok⟩

def restore (k : ℕ) : Code :=
  Raw.next (.copy 34 (header k+40)) <|
    .seq (mirrorCode k true) (.atom (.copy 0 34))

theorem restore_run (I : Store) (r : ℕ) (cap : J.Capacity s w K reserve)
    (safe : Word3.Ram.Fits w u) (cache : J.Cache u)
    (back : J.Snap m u) (val : u (header k+40) = value) :
    ∃ out t, Run I r s w (restore k) u out t ∧ t ≤ J.mirrorTime+34 ∧
      out 0 = ↑value ∧ J.intact m out := by
  have ord := cap.reg.order
  have hh := J.span_eq
  have hw := safe (header k+40)
  rw [val] at hw
  let v := set u 34 value
  have rv : Run I r s w (.atom (.copy 34 (header k+40))) u v 16 :=
    atom_value (i := .copy 34 (header k+40)) (z := value) (by simp [Instr.access];omega) val hw
  have stable (i) (hi : i ≠ 34) : v i = u i := set_ne _ _ hi
  obtain ⟨z,t,rz,cost,arr,rest⟩ := mirror_run I r cap true (rv.safe safe)
    ((stable _ (by omega)).trans cache.inputs.1.matrixBase)
    ((stable _ (by decide)).trans cache.directory.scratch)
  change ∀ i < J.span, z (header k+i) = v (J.tmp+i) at arr
  change outside v z (header k) J.span at rest
  have read : z 34 = value := (rest.middle (by decide) (by omega)).trans (set_same _ _ _)
  have ro : Run I r s w (.atom (.copy 0 34)) z (set z 0 value) 16 :=
    atom_value (i := .copy 0 34) (z := value) (by simp [Instr.access];omega) read hw
  refine ⟨_,_,.seq rv (.seq rz ro),by omega,set_same _ _ _,?_,?_⟩
  · intro i hi hu
    exact (set_ne _ _ (by omega)).trans ((rest.keep (by omega) i hi hu).trans
      ((stable _ (by omega)).trans (back.control.1 _ hi hu)))
  intro i hi
  have h : 22 ≤ i ∧ i ≠ 34 := by unfold static at hi;omega
  apply Eq.trans (set_ne _ _ (by omega))
  by_cases he : i < header k ∨ J.M ≤ i
  · exact (rest.middle h.1 (by omega)).trans ((stable _ h.2).trans (back.control.2 i hi he))
  let j := i-header k
  have hj : j < J.span := by unfold j;omega
  rw [show i = header k+j by unfold j;omega,arr _ hj,stable _ (by omega),back.copy _ hj]

end Word3.Rank.Deploy.Job
