import Word3.RankFlagMark

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition
variable {p k s w ptr n src count : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : J.Final} {m : Store}

def openTable (k : ℕ) : List Instr :=
  [.copy 0 24,.bin 1 .mul (header k+24) (header k+25),.bin 1 .mul 1 (header k+26)]

def clearTable (k : ℕ) : Code := .seq (block (openTable k)) blank

def clearFlags (k : ℕ) : Code :=
  .seq (block [.copy 0 (header k+31),.copy 1 23]) blank

def iterator (src count : ℕ) : List Instr :=
  [if src = 0 then .const 0 0 else .copy 0 src,.copy 1 count,.const 8 1]

def cursor (src count ptr n s : ℕ) (m : Store) : Prop :=
  (if src = 0 then ptr = 0 else 22 ≤ src ∧ src < s ∧ m src = ptr) ∧
    22 ≤ count ∧ count < s ∧ m count = n

theorem iterator_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (read : cursor src count ptr n s m) (hp : ptr ≤ s) (hn : n ≤ w) :
    ∃ out, Run I r s w (block (iterator src count)) m out 52 ∧
      Iterator ptr n out ∧ ∀ i, 22 ≤ i → out i = m i := by
  obtain ⟨read,hc,he,hn'⟩ := read
  let vs : List ℤ := [ptr,n,1]
  have ok : Ready I r s w m (iterator src count) vs := by
    unfold iterator
    split
    · rename_i hz
      rw [ite_eq_left hz] at read
      simp [Ready,vs,Instr.access,Instr.value,Instr.dest,Ram.set,show count ≠ 0 by omega,hn',read]
      omega
    rename_i hz
    rw [ite_eq_right hz] at read
    simp [Ready,vs,Instr.access,Instr.value,Instr.dest,Ram.set,show count ≠ 0 by omega,hn',read.2.2]
    omega
  refine ⟨_,block_run ok,?_,?_⟩
  · unfold iterator
    split <;> exact ⟨rfl,rfl,rfl⟩
  intro i hi
  exact after_fixed (by unfold iterator;split <;> simp [Fixed] <;> omega) _ _

theorem clearTable_run (I : Store) (r : ℕ) (reg : J.Regions s w) (room : J.tmp+J.power ≤ s)
    (state : J.State J.l J.t P m) (key : ℤ → ℕ) :
    ∃ out, Run I r s w (clearTable k) m out (J.power*54+90) ∧
      J.histogram key ∅ out ∧ J.inner m out := by
  have ord := reg.order
  let vs : List ℤ := [J.tmp,↑(p^(J.h+J.l)),J.power]
  have hi := J.powers.2.2.2
  have hp₁ : p^J.h*p^J.l = p^(J.h+J.l) := by rw [pow_add]
  have hp₂ : p^(J.h+J.l)*p^J.t = J.power := by exact (pow_add p (J.h+J.l) J.t).symm
  have ok : Ready I r s w m (openTable k) vs := by
    simp only [Ready,vs,openTable,Instr.value,Instr.access,Instr.dest,Op.eval,Ram.set,
      show header k+24 ≠ 0 by omega,show header k+25 ≠ 0 by omega,
      show header k+26 ≠ 0 by omega,show header k+26 ≠ 1 by omega,
      ↓reduceIte,state.fixed.directory.scratch,state.counts.hsize,
      state.counts.dsize,state.counts.tsize,Int.natAbs_natCast,← Int.natCast_mul,
      hp₁,hp₂,true_and,and_true]
    omega
  let u := after m (openTable k) vs
  have stable (i) (hi : 22 ≤ i) : u i = m i := after_fixed
    (by simp [openTable,Fixed];omega) _ _
  obtain ⟨out,rr,zero,keep⟩ :=
    blank_run (m := u) I r reg.short (by omega) room rfl rfl
  refine ⟨_,?_,?_,fun i hi hu => (keep.middle hi (Or.inl hu)).trans (stable i hi)⟩
  · exact run_lift (.seq (block_run ok) rr) (by simp [openTable];omega)
  exact fun i hi => by simpa [freq,fiber] using zero i hi

theorem clearFlags_run (I : Store) (r : ℕ) (reg : J.Regions s w)
    (cache : J.Cache m) :
    ∃ out, Run I r s w (clearFlags k) m out (J.total*54+73) ∧
      (∀ i < J.total, out (J.flags+i) = 0) ∧ outside m out J.flags J.total := by
  have ord := reg.order
  have h : J.flags+J.total = J.M := by unfold flags;have := reg.full;omega
  have hlo : J.O ≤ J.flags := Nat.le_add_right _ _
  let program : List Instr := [.copy 0 (header k+31),.copy 1 23]
  let vs : List ℤ := [J.flags,J.total]
  have hm : m (header k+31) = J.flags := cache.saved.flags
  have ok : Ready I r s w m program vs := by
    simp only [Ready,program,vs,Instr.value,Instr.access,Instr.dest,Ram.set,
      Nat.reduceEqDiff,↓reduceIte,hm,cache.directory.stride,Int.natAbs_natCast,true_and,and_true]
    omega
  let u := after m program vs
  have stable (i) (hi : 5 ≤ i) : u i = m i :=
    after_fixed (by simp [program,Fixed];omega) _ _
  obtain ⟨out,rr,zero,keep⟩ := blank_run (m := u) (b := J.flags) (n := J.total)
    I r reg.short (by omega) (by omega) rfl rfl
  exact ⟨_,run_lift (.seq (block_run ok) rr) (by simp;omega),zero,
    fun _ hi hu => (keep _ hi hu).trans (stable _ (by omega))⟩

end Word3.Rank.Deploy.Job
