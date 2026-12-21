import Word3.RankMasks

/-! Strided placement of one histogram column. Slots 0,1 name the
remaining primary rows. Slot 2 points to the current record, slot 3
to the source, and slot 4 counts its remaining columns. -/

namespace Word3.Rank.Deploy.Scatter
open Word3.Ram DotRam
variable {s w dst src n step width offset : ℕ} {m u : Store}

def address (dst width offset i : ℕ) := dst+i*width+offset

def frame (m u : Store) (dst n width offset : ℕ) :=
  ∀ i, (5 ≤ i ∧ i < 14) ∨ 22 ≤ i →
    (∀ j < n, i ≠ address dst width offset j) → u i = m i

theorem address_lt (dst : ℕ) {j : ℕ} (hw : offset < width) (h : j < n) :
    address dst width offset j < dst+n*width := by
  have ht := Nat.mul_le_mul_right width h
  rw [Nat.succ_mul] at ht
  unfold address
  omega

theorem frame.outside (h : frame m u dst n width offset) (hw : offset < width) :
    outside m u dst (n*width) := by
  intro i hi hu
  apply h i hi
  intro j hj
  have hl := address_lt dst hw hj
  have ht : dst ≤ address dst width offset j := by unfold address;omega
  omega

theorem frame.combine {x y : Store} {i j : ℕ}
    (first : frame m x dst i width offset)
    (middle : ∀ a, (5 ≤ a ∧ a < 14) ∨ 22 ≤ a → y a = x a)
    (last : frame y u (dst+i*width) j width offset) :
    frame m u dst (i+j) width offset := by
  intro a ha he
  apply Eq.trans (last a ha ?_)
  · exact (middle a ha).trans (first a ha (fun k hk => he k (by omega)))
  intro k hk
  have h := he (i+k) (by omega)
  unfold address at h ⊢
  rw [add_mul] at h
  omega

structure Row (m : Store) (dst src n step width offset : ℕ) : Prop where
  dstAddr : m 2 = dst
  srcAddr : m 3 = src
  count : m 4 = n
  stride : m 14 = step
  widthReg : m 15 = width
  off : m 16 = offset
  one : m 17 = 1

def body : Code :=
  Raw.next (.load 18 3) <|
  Raw.next (.bin 19 .add 2 16) <|
  Raw.next (.store 19 18) <|
  Raw.next (.bin 2 .add 2 15) <|
  Raw.next (.bin 3 .add 3 14) <|
  .atom (.bin 4 .sub 4 17)

def loop : Code := .loop 4 body

def kept (m u : Store) (i : ℕ) :=
  ∀ j, (j < 2 ∨ (5 ≤ j ∧ j < 18) ∨ 20 ≤ j) → j ≠ i → u j = m j

theorem body_run (I : Store) (r : ℕ) (hs : s ≤ w) (hw : offset < width)
    (hd : 22 ≤ dst) (he : dst+width ≤ s) (hu : src < s) (hstep : step ≤ 1)
    (hn : n ≤ w) (mem : Row m dst src (n+1) step width offset)
    (safe : Word3.Ram.Fits w m) :
    ∃ out, Run I r s w body m out 101 ∧ Row out (dst+width) (src+step) n step width offset ∧
      out (dst+offset) = m src ∧ kept m out (dst+offset) := by
  let a := set m 18 (m src)
  let b := set a 19 (↑(dst+offset) : ℤ)
  let c := set b (dst+offset) (m src)
  let d := set c 2 (↑(dst+width) : ℤ)
  let e := set d 3 (↑(src+step) : ℤ)
  let out := set e 4 n
  have r₁ : Run I r s w (.atom (.load 18 3)) m a 16 :=
    atom_value (i := .load 18 3) (z := m src)
      (by simp [Instr.access,mem.srcAddr];omega)
      (by rw [Instr.value,mem.srcAddr,Int.toNat_natCast]) (safe _)
  have r₂ : Run I r s w (.atom (.bin 19 .add 2 16)) a b 16 :=
    atom_value (i := .bin 19 .add 2 16) (z := ↑(dst+offset))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,a,Ram.set,Op.eval,mem.dstAddr,mem.off]) (read_nat (by omega))
  have r₃ : Run I r s w (.atom (.store 19 18)) b c 16 := by
    have addr : b 19 = ↑(dst+offset) := set_same _ _ _
    have rr := atom_value (I := I) (m := b) (r := r) (s := s) (w := w)
      (i := .store 19 18) (z := m src)
      (by simp only [Instr.access,addr,Int.toNat_natCast];omega)
      ((set_ne _ _ (by decide)).trans (set_same _ _ _)) (safe _)
    simpa only [Instr.dest,addr,Int.toNat_natCast] using rr
  have mid (j) (hi : j < 18 ∨ 20 ≤ j) (hj : j ≠ dst+offset) : c j = m j :=
    (set_ne _ _ hj).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  have low (j) (hi : j < 18) := mid j (Or.inl hi) (by omega)
  have r₄ : Run I r s w (.atom (.bin 2 .add 2 15)) c d 16 :=
    atom_value (i := .bin 2 .add 2 15) (z := ↑(dst+width))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,low 2 (by decide),low 15 (by decide),mem.dstAddr,mem.widthReg,Op.eval];omega)
      (read_nat (by omega))
  have r₅ : Run I r s w (.atom (.bin 3 .add 3 14)) d e 16 :=
    atom_value (i := .bin 3 .add 3 14) (z := ↑(src+step))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,d,Ram.set,low 3 (by decide),low 14 (by decide),
        mem.srcAddr,mem.stride]) (read_nat (by omega))
  have r₆ : Run I r s w (.atom (.bin 4 .sub 4 17)) e out 16 :=
    atom_value (i := .bin 4 .sub 4 17) (z := n)
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,e,d,Ram.set,low 4 (by decide),low 17 (by decide),
        mem.count,mem.one]) (read_nat hn)
  have late (j) (hi : j < 2 ∨ 5 ≤ j) : out j = c j :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  have keep : kept m out (dst+offset) :=
    fun _ hi hj => (late _ (by omega)).trans (mid _ (by omega) hj)
  refine ⟨_,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ r₆)))),?_,
    (late _ (by omega)).trans (set_same _ _ _),keep⟩
  exact ⟨(set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans (set_same _ _ _)),
    (set_ne _ _ (by decide)).trans (set_same _ _ _),set_same _ _ _,
    (keep _ (by decide) (by omega)).trans mem.stride,(keep _ (by decide) (by omega)).trans mem.widthReg,
    (keep _ (by decide) (by omega)).trans mem.off,(keep _ (by decide) (by omega)).trans mem.one⟩

end Word3.Rank.Deploy.Scatter
