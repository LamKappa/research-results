import Word3.RankPartitionTable

/-! Direct-address collision and bucket refinement, one item at a time. -/

namespace Word3.Rank.Partition
open Word3.Ram DotRam Raw
variable {a b i j n p k v o s w c acc : ℕ} {m u : Store}

structure Reg (m : Store) (p b i j n o acc : ℕ) : Prop where
  score : m 0 = acc
  tag : m 2 = i
  row : m 3 = j
  left : m 4 = n
  base : m 14 = b
  prime : m 15 = p
  one : m 16 = 1
  output : m 20 = o

def locate : Code :=
  Raw.next (.load 17 2) <|
  Raw.next (.bin 17 .mul 17 15) <|
  Raw.next (.load 1 3) <|
  Raw.next (.bin 17 .add 17 1) <|
  Raw.next (.bin 17 .add 17 17) <|
  .atom (.bin 17 .add 17 14)

def increment : Code :=
  Raw.next (.load 18 17) <|
  Raw.next (.bin 0 .add 0 18) <|
  Raw.next (.bin 0 .add 0 18) <|
  Raw.next (.bin 1 .add 18 16) <|
  Raw.next (.store 17 1) <|
  .atom (.bin 17 .add 17 16)

def remember : Code :=
  .seq (.test 18 (.atom (.bin 19 .sub 4 16)) (.atom (.load 19 17)))
    (Raw.next (.store 17 19) (.atom (.store 20 19)))

def further : Code :=
  Raw.next (.bin 2 .add 2 16) <|
  Raw.next (.bin 3 .add 3 16) <|
  Raw.next (.bin 20 .add 20 16) <|
  .atom (.bin 4 .sub 4 16)

def item : Code := .seq locate (.seq increment (.seq remember further))

theorem locate_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (_hi : 22 ≤ i) (hj : 22 ≤ j) (hi' : i < s) (hj' : j < s)
    (hk : k ≤ w) (hold : m i = ↑k) (hnew : m j = ↑v)
    (hslot : slot b (k*p+v) < s) (h : Reg m p b i j n o acc) :
    ∃ out, Run I r s w locate m out 101 ∧ Reg out p b i j n o acc ∧
      out 17 = ↑(slot b (k*p+v)) ∧ preserve m out ∧ ∀ t, 22 ≤ t → out t = m t := by
  let u₁ := set m 17 k
  let u₂ := set u₁ 17 (↑(k*p) : ℤ)
  let u₃ := set u₂ 1 v
  let u₄ := set u₃ 17 (↑(k*p+v) : ℤ)
  let u₅ := set u₄ 17 (↑(2*(k*p+v)) : ℤ)
  let u₆ := set u₅ 17 (↑(slot b (k*p+v)) : ℤ)
  unfold slot at hslot
  have r₁ : Run I r s w (.atom (.load 17 2)) m u₁ 16 :=
    atom_value (i := .load 17 2) (z := ↑k) (by simp [Instr.access,h.tag];omega)
      (by simp [Instr.value,h.tag,hold]) (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 17 .mul 17 15)) u₁ u₂ 16 :=
    atom_value (i := .bin 17 .mul 17 15) (z := ↑(k*p)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₁,Ram.set,h.prime]) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.load 1 3)) u₂ u₃ 16 :=
    atom_value (i := .load 1 3) (z := ↑v)
      (by simp [Instr.access,u₂,u₁,Ram.set,h.row];omega)
      (by simp [Instr.value,u₂,u₁,Ram.set,h.row,hnew,show j ≠ 17 by omega])
      (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.bin 17 .add 17 1)) u₃ u₄ 16 :=
    atom_value (i := .bin 17 .add 17 1) (z := ↑(k*p+v)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₃,u₂,Ram.set]) (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.bin 17 .add 17 17)) u₄ u₅ 16 :=
    atom_value (i := .bin 17 .add 17 17) (z := ↑(2*(k*p+v))) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₄,two_mul]) (by rw [Int.natAbs_natCast];omega)
  have r₆ : Run I r s w (.atom (.bin 17 .add 17 14)) u₅ u₆ 16 :=
    atom_value (i := .bin 17 .add 17 14) (z := ↑(slot b (k*p+v))) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₅,u₄,u₃,u₂,u₁,Ram.set,h.base,slot,add_comm])
      (by rw [Int.natAbs_natCast];unfold slot;omega)
  have same (t : ℕ) (h₁ : t ≠ 1) (h₂ : t ≠ 17) : u₆ t = m t := by
    simp [u₆,u₅,u₄,u₃,u₂,u₁,Ram.set,h₁,h₂]
  refine ⟨u₆,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ r₆)))),?_,set_same _ _ _,
    fun t ht ht' => same _ (by omega) (by omega),fun t ht => same _ (by omega) (by omega)⟩
  exact ⟨(same _ (by decide) (by decide)).trans h.score,(same _ (by decide) (by decide)).trans h.tag,
    (same _ (by decide) (by decide)).trans h.row,(same _ (by decide) (by decide)).trans h.left,
    (same _ (by decide) (by decide)).trans h.base,(same _ (by decide) (by decide)).trans h.prime,
    (same _ (by decide) (by decide)).trans h.one,(same _ (by decide) (by decide)).trans h.output⟩

theorem increment_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (ha : 22 ≤ a) (ha' : a+1 < s) (hc : m a = c) (hc' : c+1 ≤ w)
    (hacc : acc+2*c ≤ w) (hptr : m 17 = a) (h : Reg m p b i j n o acc) :
    ∃ out, Run I r s w increment m out 101 ∧ Reg out p b i j n o (acc+2*c) ∧
      out 17 = ↑(a+1) ∧ out 18 = c ∧ out a = ↑(c+1) ∧ preserve m out ∧
      ∀ t, 22 ≤ t → t ≠ a → out t = m t := by
  let u₁ := set m 18 c
  let u₂ := set u₁ 0 (↑(acc+c) : ℤ)
  let u₃ := set u₂ 0 (↑(acc+2*c) : ℤ)
  let u₄ := set u₃ 1 (↑(c+1) : ℤ)
  let u₅ := set u₄ a (↑(c+1) : ℤ)
  let u₆ := set u₅ 17 (↑(a+1) : ℤ)
  have r₁ : Run I r s w (.atom (.load 18 17)) m u₁ 16 :=
    atom_value (i := .load 18 17) (z := ↑c) (by simp [Instr.access,hptr];omega)
      (by simp [Instr.value,hptr,hc]) (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 0 .add 0 18)) u₁ u₂ 16 :=
    atom_value (i := .bin 0 .add 0 18) (z := ↑(acc+c)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₁,Ram.set,h.score]) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.bin 0 .add 0 18)) u₂ u₃ 16 :=
    atom_value (i := .bin 0 .add 0 18) (z := ↑(acc+2*c)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₂,u₁,Ram.set];omega) (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.bin 1 .add 18 16)) u₃ u₄ 16 :=
    atom_value (i := .bin 1 .add 18 16) (z := ↑(c+1)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₃,u₂,u₁,Ram.set,h.one]) (by rw [Int.natAbs_natCast];omega)
  have hp₄ : u₄ 17 = a := by simp [u₄,u₃,u₂,u₁,Ram.set,hptr]
  have r₅ : Run I r s w (.atom (.store 17 1)) u₄ u₅ 16 := by
    have hr := atom_value (i := .store 17 1) (I := I) (m := u₄) (s := s) (r := r) (w := w)
      (z := ↑(c+1)) (by simp [Instr.access,hp₄];omega) (by rw [Instr.value];exact set_same _ _ _)
      (by rw [Int.natAbs_natCast];omega)
    simpa only [Instr.dest,hp₄,Int.toNat_natCast] using hr
  have r₆ : Run I r s w (.atom (.bin 17 .add 17 16)) u₅ u₆ 16 :=
    atom_value (i := .bin 17 .add 17 16) (z := ↑(a+1)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₅,u₄,u₃,u₂,u₁,Ram.set,h.one,hptr,
        show 17 ≠ a by omega,show 16 ≠ a by omega]) (by rw [Int.natAbs_natCast];omega)
  have same (t : ℕ) (ht : 2 ≤ t) (hne : t ≠ 17 ∧ t ≠ 18 ∧ t ≠ a) : u₆ t = m t := by
    simp [u₆,u₅,u₄,u₃,u₂,u₁,Ram.set,hne.1,hne.2.1,hne.2.2,
      show t ≠ 1 by omega,show t ≠ 0 by omega]
  refine ⟨u₆,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ r₆)))),?_,set_same _ _ _,?_,?_,
    fun t ht ht' => same _ (by omega) (by omega),fun t ht hn => same _ (by omega) (by omega)⟩
  · exact ⟨by simp [u₆,u₅,u₄,u₃,Ram.set,show 0 ≠ a by omega],(same _ (by decide) (by omega)).trans h.tag,
      (same _ (by decide) (by omega)).trans h.row,(same _ (by decide) (by omega)).trans h.left,
      (same _ (by decide) (by omega)).trans h.base,(same _ (by decide) (by omega)).trans h.prime,
      (same _ (by decide) (by omega)).trans h.one,(same _ (by decide) (by omega)).trans h.output⟩
  · simp [u₆,u₅,u₄,u₃,u₂,u₁,Ram.set,show 18 ≠ a by omega]
  · exact (set_ne _ _ (by omega)).trans (set_same _ _ _)

end Word3.Rank.Partition
