import Word3.RankIDSequence

/-! Prepend a residue to the packed label of every original occurrence.
The current vector lengths and powers live in header slots and are read
by the same uniform program for all input lengths. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition Packed
variable {p k s w f n j dest : ℕ} [hp : Fact p.Prime] {J : Job p k} {m : Store}

def sources (k f : ℕ) : List Instr :=
  [.bin 0 .mul 6 23,.bin 0 .add 22 0,.copy 1 (header k+24+f),
   .copy 2 (header k+28+f),.copy 3 23]

def increment (p k f : ℕ) : List Instr :=
  [.const 1 1,.bin (header k+8+f) .add (header k+8+f) 1,
   .const 1 p,.bin (header k+24+f) .mul (header k+24+f) 1]

def stamp (p k f : ℕ) : Code :=
  .seq (block (sources k f)) (.seq (line true) (block (increment p k f)))

structure Cursor (k f p n dest : ℕ) (m : Store) : Prop where
  count : m (header k+8+f) = n
  power : m (header k+24+f) = ↑(p^n)
  address : m (header k+28+f) = dest

theorem sources_run (I : Store) (r : ℕ) (reg : J.Regions s w) (hf : f < 3)
    (dir : J.Directory m) (hj : j < J.H) (h6 : m 6 = j)
    (cur : Cursor k f p n dest m) (hd : dest ≤ J.M) (hw : p^n ≤ w) :
    ∃ u, Run I r s w (block (sources k f)) m u 86 ∧
      u 0 = ↑(J.rows+j*J.total) ∧ u 1 = ↑(p^n) ∧ u 2 = dest ∧ u 3 = J.total ∧
      ∀ i, 5 ≤ i → u i = m i := by
  have ord := reg.order
  have hr : J.rows+j*J.total + J.total ≤ J.ids := row_end reg hj
  let vs : List ℤ := [↑(j*J.total),↑(J.rows+j*J.total),↑(p^n),dest,J.total]
  have ok : Ready I r s w m (sources k f) vs := by
    simp only [Ready,sources,vs,Instr.access,Instr.dest,Instr.value,Op.eval,Ram.set,
      show header k+24+f ≠ 0 by omega,show header k+28+f ≠ 0 by omega,
      show header k+28+f ≠ 1 by omega,↓reduceIte,Nat.reduceEqDiff,
      dir.rows,dir.stride,h6,cur.power,cur.address,Int.natAbs_natCast,← Int.natCast_mul,
      ← Int.natCast_add,true_and,and_true]
    omega
  exact ⟨_,block_run ok,rfl,rfl,rfl,rfl,fun _ _ => after_fixed (by simp [sources,Fixed];omega) _ _⟩

theorem increment_run (I : Store) (r : ℕ) (hf : f < 3)
    (hs : header k+32 < s) (hcount : m (header k+8+f) = n)
    (hpow : m (header k+24+f) = ↑(p^n)) (hw : p^(n+1) ≤ w) :
    ∃ u, Run I r s w (block (increment p k f)) m u 69 ∧
      u (header k+8+f) = ↑(n+1) ∧ u (header k+24+f) = ↑(p^(n+1)) ∧
      ∀ i, 5 ≤ i → i ≠ header k+8+f → i ≠ header k+24+f → u i = m i := by
  have hp₀ : 1 < p := hp.out.one_lt
  have hp₁ : p ≤ w := (Nat.le_self_pow (by omega : n+1 ≠ 0) p).trans hw
  have hn := (Nat.lt_pow_self hp₀ (n := n+1)).le.trans hw
  let vs : List ℤ := [1,↑(n+1),p,↑(p^(n+1))]
  have ok : Ready I r s w m (increment p k f) vs := by
    simp only [Ready,increment,vs,Instr.access,Instr.dest,Instr.value,Op.eval,Ram.set,
      show header k+8+f ≠ 1 by omega,show header k+24+f ≠ 1 by omega,
      show header k+24+f ≠ header k+8+f by omega,↓reduceIte,
      hcount,hpow,Int.natAbs_natCast,Int.natAbs_one,← Int.natCast_mul,
      ← pow_succ,true_and,and_true]
    omega
  refine ⟨_,block_run ok,?_,set_same _ _ _,fun _ _ _ _ => after_fixed (by simp [increment,Fixed];omega) _ _⟩
  simp only [after,increment,vs,Instr.dest,Ram.set,show header k+8+f ≠ header k+24+f by omega,
    show header k+8+f ≠ 1 by omega,↓reduceIte]

omit hp in
theorem mix_valid {x y : ℕ} (hx : x < p) (hy : y < p^n) (hw : p^(n+1) ≤ w) :
    Allowed true x y (p^n) w := by
  have h := Nat.mul_le_mul_right (p^n) hx
  rw [Nat.succ_mul,mul_comm p (p^n),← pow_succ] at h
  have hp₁ : p ≤ w := (Nat.le_self_pow (by omega : n+1 ≠ 0) p).trans hw
  constructor <;> simp only [mix,↓reduceIte,← Int.natCast_mul,← Int.natCast_add,
    Int.natAbs_natCast] <;> intros <;> omega

structure Stamped (J : Job p k) (f n j dest : ℕ) (old : Fin J.total → ℕ)
    (m u : Store) : Prop where
  count : u (header k+8+f) = ↑(n+1)
  power : u (header k+24+f) = ↑(p^(n+1))
  label : ∀ i : Fin J.total,
    u (dest+i.val) = ↑(((J.row j) (J.all i)).val*p^n+old i)
  frame : ∀ i, (5 ≤ i ∧ i < 14) ∨ 22 ≤ i → i ≠ header k+8+f → i ≠ header k+24+f →
    i < dest ∨ dest+J.total ≤ i → u i = m i

theorem stamp_run (I : Store) (r : ℕ) (reg : J.Regions s w) (hf : f < 3)
    (cache : J.Cache m) (hj : j < J.H) (h6 : m 6 = j)
    (cur : Cursor k f p n dest m) (hd : J.O ≤ dest) (he : dest+J.total ≤ J.M)
    (hw : p^(n+1) ≤ w) {old : Fin J.total → ℕ} (hold : ∀ i, old i < p^n)
    (hv : ∀ i : Fin J.total, m (dest+i.val) = ↑(old i)) :
    ∃ out time, Run I r s w (stamp p k f) m out time ∧ time ≤ J.total*139+177 ∧
      J.Stamped f n j dest old m out := by
  have ord := reg.order
  have hr : J.rows+j*J.total+J.total ≤ J.ids := row_end reg hj
  have hw' : p^n ≤ w := (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ _)).trans hw
  obtain ⟨u,ru,h0,h1,h2,h3,fu⟩ :=
    sources_run I r reg hf cache.directory hj h6 cur (by omega) hw'
  have read (i : Fin J.total) : u (J.rows + j * J.total + i.val) = ↑((J.row j) (J.all i)).val :=
    (fu _ (by omega)).trans (cache.projections.projections ⟨j,hj⟩ i)
  have oldU (i : Fin J.total) : u (dest+i.val) = ↑(old i) := (fu _ (by omega)).trans (hv i)
  have ok (i : ℕ) (hi : i < J.total) :
      Allowed true (u (J.rows + j*J.total+i)) (u (dest+i)) (p^n) w := by
    rw [read ⟨i,hi⟩,oldU ⟨i,hi⟩]
    exact mix_valid (ZMod.val_lt _) (hold _) hw
  obtain ⟨v,t,rv,hc,values,fv⟩ :=
    line_run I r reg.short (by omega) (by omega) (by omega) (by omega) (by omega) h0 h1 h2 h3 ok
  obtain ⟨out,ro,co,po,fo⟩ := increment_run (s := s) (m := v) (p := p) (k := k) (n := n)
    I r hf (by omega) ((fv.middle (by omega) (by omega)).trans ((fu _ (by omega)).trans cur.count))
    ((fv.middle (by omega) (by omega)).trans ((fu _ (by omega)).trans cur.power)) hw
  refine ⟨_,_,.seq ru (.seq rv ro),by omega,co,po,?_,?_⟩
  · intro i
    rw [fo _ (by omega) (by omega) (by omega),values _ i.isLt,read i,oldU i]
    simp [mix]
  exact fun i hi ha hb he' => (fo _ (by omega) ha hb).trans
    ((fv _ hi he').trans (fu _ (by omega)))

end Word3.Rank.Deploy.Job
