import Word3.RankRam

/-!
Apply one fixed row to an arbitrary number of stored digit vectors.
The loop runs forward and writes exactly one scalar per item. The input
matrix and the row may overlap but must end before the output segment.
-/

namespace Word3.Rank.BatchRam
open Word3.Ram DotRam
variable {p d n r s w a b c : ℕ} [hp : Fact p.Prime] {I m : Store}

def item (p : ℕ) : Code :=
  .seq (.atom (.copy 1 9))
  (.seq (.atom (.copy 2 10))
  (.seq (DotRam.code p)
  (.seq (.atom (.store 12 3))
  (.seq (.atom (.bin 12 .add 12 8))
        (.atom (.bin 11 .sub 11 8))))))

def program (p : ℕ) : Code := .loop 11 (item p)

structure Header (m : Store) (a b c d n : ℕ) : Prop where
  data : m 0 = a
  key : m 9 = b
  width : m 10 = d
  count : m 11 = n
  dest : m 12 = c

def MatrixData (m : Store) (a : ℕ) (xs : Fin n → Dig p d) : Prop :=
  ∀ i, Block m (a+i.val*d) (xs i)

def Frame (m m' : Store) (c n : ℕ) : Prop :=
  ∀ i, 13 ≤ i → (i < c ∨ c+n ≤ i) → m' i = m i

theorem Frame.chain {m' m'' : Store} (x : Frame m m' c 1) (y : Frame m' m'' (c+1) n) :
    Frame m m'' c (n+1) := by
  intro i hi hout
  exact (y i hi (by omega)).trans (x i hi (by omega))

omit hp in
theorem Frame.block {m' : Store} {x : Dig p d} (h : Frame m m' c n)
    (ha : 13 ≤ a) (hle : a+d ≤ c) (hx : Block m a x) : Block m' a x :=
  fun i => (h _ (by omega) (Or.inl (by omega))).trans (hx i)

theorem item_run (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (x y : Dig p d) (ha : 13 ≤ a) (hb : 13 ≤ b) (ha' : a+d ≤ c) (hb' : b+d ≤ c)
    (hc : c+(n+1) ≤ s) (hm : Header m a b c d (n+1)) (hx : Block m a x) (hy : Block m b y) :
    ∃ out, Run I r s w (item p) m out (139*d+139) ∧
      Frame m out c 1 ∧ Header out (a+d) b (c+1) d n ∧ out c = ↑(∑ i, x i * y i).val := by
  let m1 := set m 1 b
  let m2 := set m1 2 d
  have r1 : Run I r s w (.atom (.copy 1 9)) m m1 16 := by
    refine atom_value (i := .copy 1 9) (z := ↑b) ?_ hm.key ?_
    · simp [Instr.access];omega
    · rw [Int.natAbs_natCast];omega
  have r2 : Run I r s w (.atom (.copy 2 10)) m1 m2 16 := by
    refine atom_value (i := .copy 2 10) (z := ↑d) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simp [Instr.value,m1,Ram.set,hm.width]
    · rw [Int.natAbs_natCast];omega
  have h0 : Stable m m := fun _ _ => rfl
  have h2 : Stable m m2 := (h0.update 1 (by decide) _).update 2 (by decide) _
  obtain ⟨m3,r3,h3,rgs⟩ := execute_state I r hs hw x y
    (show 9 ≤ a by omega) (show 9 ≤ b by omega) (by omega) (by omega)
    (m := m2) (by simp [m2,m1,Ram.set,hm.data]) (by simp [m2,m1,Ram.set]) (by simp [m2])
    (h2.block (by omega) hx) (h2.block (by omega) hy)
  have pres := h2.trans h3
  let v := (∑ i, x i * y i).val
  have hdest : m3 12 = c := (pres 12 (by decide)).trans hm.dest
  have hcount : m3 11 = n+1 := by simpa using (pres 11 (by decide)).trans hm.count
  have hdaddr : (m3 12).toNat = c := by rw [hdest,Int.toNat_natCast]
  let m4 := set m3 c v
  let m5 := set m4 12 (↑(c+1) : ℤ)
  let m6 := set m5 11 n
  have r4 : Run I r s w (.atom (.store 12 3)) m3 m4 16 := by
    have hv := ZMod.val_lt (∑ i, x i * y i)
    have hh := prime_width hw
    have aux := atom_value (m := m3) (s := s) (w := w) (r := r) (I := I)
      (i := .store 12 3) (z := ↑v)
      (by simp [Instr.access,hdest];omega) rgs.acc
      (by rw [Int.natAbs_natCast]; unfold v;omega)
    simpa only [Instr.dest,hdaddr] using aux
  have pres4 (i : ℕ) (hi : i ≤ 12) : m4 i = m3 i := set_ne _ _ (by omega)
  have r5 : Run I r s w (.atom (.bin 12 .add 12 8)) m4 m5 16 := by
    refine atom_value (i := .bin 12 .add 12 8) (z := ↑(c+1)) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simp [Instr.value,Op.eval,pres4 12 (by decide),pres4 8 (by decide),hdest,rgs.one]
    · rw [Int.natAbs_natCast];omega
  have r6 : Run I r s w (.atom (.bin 11 .sub 11 8)) m5 m6 16 := by
    refine atom_value (i := .bin 11 .sub 11 8) (z := ↑n) ?_ ?_ ?_
    · simp [Instr.access];omega
    · simp [Instr.value,Op.eval,m5,Ram.set,pres4 11 (by decide),pres4 8 (by decide),hcount,rgs.one]
    · rw [Int.natAbs_natCast];omega
  refine ⟨m6,?_,?_,?_,?_⟩
  · rw [show 139*d+139 = 16+(16+(139*d+54+(16+(16+16+1)+1)+1)+1)+1 by omega]
    have assembled := Run.seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 r6))))
    exact assembled
  · intro i hi hout
    exact (set_ne _ _ (show i ≠ 11 by omega)).trans
      ((set_ne _ _ (show i ≠ 12 by omega)).trans
      ((set_ne _ _ (show i ≠ c by omega)).trans (pres _ (by omega))))
  · have hx0 : m6 0 = ↑(a+d) := by
      simp [m6,m5,Ram.set,pres4 0 (by decide),rgs.left]
    refine ⟨hx0,?_,?_,?_,?_⟩
    · simp [m6,m5,Ram.set,pres4 9 (by decide),pres 9 (by decide),hm.key]
    · simp [m6,m5,Ram.set,pres4 10 (by decide),pres 10 (by decide),hm.width]
    · simp [m6]
    · simp [m6,m5,Ram.set]
  · exact (set_ne _ _ (show c ≠ 11 by omega)).trans
      ((set_ne _ _ (show c ≠ 12 by omega)).trans (set_same _ _ _))


theorem batch (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (xs : Fin n → Dig p d) (y : Dig p d) (ha : 13 ≤ a) (hb : 13 ≤ b)
    (ha' : a+n*d ≤ c) (hb' : b+d ≤ c) (hc : c+n ≤ s)
    (hm : Header m a b c d n) (hx : MatrixData m a xs) (hy : Block m b y) :
    ∃ out, Run I r s w (program p) m out (n*(139*d+143)+3) ∧
      Frame m out c n ∧ Header out (a+n*d) b (c+n) d 0 ∧
      ∀ i, out (c+i.val) = ↑(∑ j, xs i j * y j).val := by
  induction n generalizing m a c with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.add_zero]
    exact ⟨m,.stop (by omega) (by simpa using hm.count),fun _ _ _ => rfl,hm,
      fun i => i.elim0⟩
  | succ n ih =>
    rw [Nat.succ_mul] at ha'
    have hx0 : Block m a (xs 0) := by simpa using hx 0
    obtain ⟨mid,r1,h1,hm1,hout⟩ := item_run I r hs hw (xs 0) y ha hb
      (by omega) hb' hc hm hx0 hy
    have htail : MatrixData mid (a+d) (Fin.tail xs : Fin n → Dig p d) := by
      intro i
      have hle := Nat.mul_le_mul_right d i.isLt
      rw [Nat.succ_mul] at hle
      apply h1.block (by omega) (by omega)
      have he : a+d+i.val*d = a+i.succ.val*d := by
        rw [Fin.val_succ,Nat.succ_mul];omega
      rw [he]
      exact hx i.succ
    obtain ⟨out,r2,h2,hm2,hres⟩ := ih (Fin.tail xs) (by omega) (by omega) (by omega)
      (by omega) hm1 htail (h1.block hb hb' hy)
    refine ⟨out,?_,h1.chain h2,?_,?_⟩
    · rw [Nat.succ_mul,show n*(139*d+143)+(139*d+143)+3 =
        139*d+139+(n*(139*d+143)+3)+4 by omega]
      exact .next (by omega) (by rw [hm.count];omega) r1 r2
    · rw [Nat.succ_mul,show a+(n*d+d)=a+d+n*d by omega,show c+(n+1)=c+1+n by omega]
      exact hm2
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.add_zero,h2 c (by omega) (Or.inl (by omega))]
      exact hout
    | succ i =>
      rw [show c+i.succ.val = c+1+i.val by simp; omega]
      exact hres i

theorem size (p : ℕ) : (program p).size = p+324 := by
  simp [program,item,Code.size,Instr.size,DotRam.code_size]
  omega

/-- The tabulated candidate is the same one used by the selection proof. -/
theorem batch_menu (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p*p ≤ w)
    (xs : Fin n → Dig p d) (K : ℕ) (i : Index p d K) (ha : 13 ≤ a) (hb : 13 ≤ b)
    (ha' : a+n*d ≤ c) (hb' : b+d ≤ c) (hc : c+n ≤ s)
    (hm : Header m a b c d n) (hx : MatrixData m a xs)
    (hy : Block m b (wordVector p d K i)) :
    ∃ out, Run I r s w (program p) m out (n*(139*d+143)+3) ∧
      Frame m out c n ∧ Header out (a+n*d) b (c+n) d 0 ∧
      ∀ j, out (c+j.val) = ↑((menu p d K i) (xs j)).val := by
  obtain ⟨out,hr,ho,hreg,hres⟩ := batch I r hs hw xs _ ha hb ha' hb' hc hm hx hy
  refine ⟨out,hr,ho,hreg,?_⟩
  intro j
  rw [← Rows.evaluated_eq]
  change out _ = ↑(Rows.dot (xs j) (wordVector p d K i)).1.val
  rw [Rows.dot_value]
  exact hres j

end Word3.Rank.BatchRam
