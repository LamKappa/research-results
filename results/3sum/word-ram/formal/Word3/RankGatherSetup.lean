import Word3.RankGather

/-! Descriptor words 22–24 store the common projection base, row stride
and scratch address. A side descriptor is a triple of addresses and length.
Registers 5–13 of the scan are not used for scratch. -/

namespace Word3.Rank.Partition
open Word3.Ram DotRam

def loadParams (t : ℕ) : Code :=
  Raw.next (.copy 2 (t+1)) <|
  Raw.next (.copy 3 24) <|
  Raw.next (.copy 4 (t+2)) <|
  Raw.next (.bin 14 .mul 6 23) <|
  Raw.next (.bin 14 .add 22 14) <|
  .atom (.const 15 1)

def setParams (t : ℕ) : Code :=
  Raw.next (.copy 2 t) <|
  Raw.next (.copy 14 3) <|
  Raw.next (.copy 3 24) <|
  .atom (.copy 4 (t+2))

def arrange (t : ℕ) := Code.seq (loadParams t) (.seq (.loop 4 gatherOne) (setParams t))
def sideCode (p t : ℕ) := Code.seq (arrange t) (program p)
def sideTicks (p n : ℕ) := price p n + 122*n+174

structure Descriptor where
  tags : ℕ
  positions : ℕ
  len : ℕ

structure Shared where
  base : ℕ
  stride : ℕ
  tmp : ℕ

def rowBase (S : Shared) (j : ℕ) := S.base + j*S.stride

structure Placed (m : Store) (S : Shared) (D : Descriptor) (t : ℕ) : Prop where
  base : m 22 = S.base
  stride : m 23 = S.stride
  tmp : m 24 = S.tmp
  tags : m t = D.tags
  positions : m (t+1) = D.positions
  len : m (t+2) = D.len

structure Shape (S : Shared) (D : Descriptor) (p t s : ℕ) : Prop where
  header : 25 ≤ t
  headerEnd : t+2 < S.tmp
  tags : 22 ≤ D.tags
  positions : 22 ≤ D.positions
  tagsEnd : D.tags + D.len ≤ S.tmp
  posEnd : D.positions + D.len ≤ S.tmp
  matrix : 22 ≤ S.base
  capacity : endAt (S.tmp+D.len) p D.len ≤ s

variable {A : Type} {p s w t j acc : ℕ} {m u v : Store} {S : Shared} {D : Descriptor}

theorem Shape.temp (h : Shape S D p t s) : S.tmp+D.len ≤ s := by
  have := h.capacity
  unfold endAt outBase at this
  omega

theorem Shape.words (h : Shape S D p t s) : 25 < S.tmp :=
  lt_of_le_of_lt ((Nat.le_add_right _ 2).trans' h.header) h.headerEnd

def Ranges (m u : Store) (S : Shared) (hi : ℕ) :=
  ∀ i, 22 ≤ i → (i < S.tmp ∨ hi ≤ i) → u i = m i

theorem Placed.move {q : ℕ} (h : Placed m S D t) (layout : Shape S D p t s)
    (stable : Ranges m u S q) : Placed u S D t := by
  have ha := layout.header
  have he := layout.headerEnd
  have read (i) (hi : 22 ≤ i) (hi' : i < S.tmp) := stable i hi (Or.inl hi')
  exact ⟨(read _ (by decide) (by omega)).trans h.base,(read _ (by decide) (by omega)).trans h.stride,
    (read _ (by decide) (by omega)).trans h.tmp,(read _ (by omega) (by omega)).trans h.tags,
    (read _ (by omega) (by omega)).trans h.positions,(read _ (by omega) (by omega)).trans h.len⟩

theorem load_params (I : Store) (r : ℕ) (hs : s ≤ w) (layout : Shape S D p t s)
    (h : Placed m S D t) (hj : m 6 = j) (hl : rowBase S j ≤ S.tmp) :
    ∃ out, Run I r s w (loadParams t) m out 101 ∧
      GatherState out D.positions S.tmp D.len (rowBase S j) ∧
      out 0 = m 0 ∧ preserve m out ∧ ∀ k, 22 ≤ k → out k = m k := by
  have ht := layout.temp
  have h₀ := layout.header
  have h₁ := layout.headerEnd
  have h₂ := layout.posEnd
  unfold rowBase at hl
  let m₁ := set m 2 D.positions
  let m₂ := set m₁ 3 S.tmp
  let m₃ := set m₂ 4 D.len
  let m₄ := set m₃ 14 (↑(j*S.stride) : ℤ)
  let m₅ := set m₄ 14 (↑(rowBase S j) : ℤ)
  let m₆ := set m₅ 15 1
  have r₁ : Run I r s w (.atom (.copy 2 (t+1))) m m₁ 16 :=
    atom_value (i := .copy 2 (t+1)) (z := ↑D.positions)
      (by simp [Instr.access];omega) h.positions (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.copy 3 24)) m₁ m₂ 16 :=
    atom_value (i := .copy 3 24) (z := ↑S.tmp)
      (by simp [Instr.access];omega) ((set_ne _ _ (by decide)).trans h.tmp)
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.copy 4 (t+2))) m₂ m₃ 16 :=
    atom_value (i := .copy 4 (t+2)) (z := ↑D.len)
      (by simp [Instr.access];omega)
      ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans h.len))
      (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.bin 14 .mul 6 23)) m₃ m₄ 16 :=
    atom_value (i := .bin 14 .mul 6 23) (z := ↑(j*S.stride))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,m₃,m₂,m₁,Ram.set,hj,h.stride])
      (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.bin 14 .add 22 14)) m₄ m₅ 16 :=
    atom_value (i := .bin 14 .add 22 14) (z := ↑(rowBase S j))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,m₄,m₃,m₂,m₁,Ram.set,h.base,rowBase])
      (by rw [Int.natAbs_natCast];unfold rowBase;omega)
  have r₆ : Run I r s w (.atom (.const 15 1)) m₅ m₆ 16 :=
    atom_value (i := .const 15 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have fixed (k) (hk : k=0 ∨ (5≤k ∧ k<14) ∨ 22≤k) : m₆ k = m k :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))))
  refine ⟨m₆,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ r₆)))),?_,fixed _ (by decide),
    fun k hl hu => fixed k (by omega),fun k hl => fixed k (by omega)⟩
  constructor <;> simp [m₆,m₅,m₄,m₃,m₂,m₁,Ram.set]

theorem set_params (I : Store) (r : ℕ) (hs : s ≤ w) (layout : Shape S D p t s)
    (h : Placed m S D t) (ha : m 0 = acc) (hb : m 3 = ↑(S.tmp+D.len)) :
    ∃ out, Run I r s w (setParams t) m out 67 ∧
      Input out (S.tmp+D.len) D.tags S.tmp D.len acc ∧ preserve m out ∧
      ∀ k, 22 ≤ k → out k = m k := by
  have ht := layout.temp
  have h₀ := layout.header
  have h₁ := layout.headerEnd
  have h₂ := layout.tagsEnd
  let m₁ := set m 2 D.tags
  let m₂ := set m₁ 14 (↑(S.tmp+D.len) : ℤ)
  let m₃ := set m₂ 3 S.tmp
  let m₄ := set m₃ 4 D.len
  have r₁ : Run I r s w (.atom (.copy 2 t)) m m₁ 16 :=
    atom_value (i := .copy 2 t) (z := ↑D.tags)
      (by simp [Instr.access];omega) h.tags (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.copy 14 3)) m₁ m₂ 16 :=
    atom_value (i := .copy 14 3) (z := ↑(S.tmp+D.len))
      (by simp [Instr.access];omega) ((set_ne _ _ (by decide)).trans hb)
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.copy 3 24)) m₂ m₃ 16 :=
    atom_value (i := .copy 3 24) (z := ↑S.tmp)
      (by simp [Instr.access];omega) ((set_ne _ _ (by decide)).trans
        ((set_ne _ _ (by decide)).trans h.tmp)) (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.copy 4 (t+2))) m₃ m₄ 16 :=
    atom_value (i := .copy 4 (t+2)) (z := ↑D.len)
      (by simp [Instr.access];omega) ((set_ne _ _ (by omega)).trans
        ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans h.len)))
      (by rw [Int.natAbs_natCast];omega)
  have fixed (k) (hk : (5≤k ∧ k<14) ∨ 22≤k) : m₄ k = m k :=
    (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))
  refine ⟨m₄,.seq r₁ (.seq r₂ (.seq r₃ r₄)),?_,fun k hl hu => fixed k (by omega),
    fun k hl => fixed k (by omega)⟩
  constructor <;> simp [m₄,m₃,m₂,m₁,Ram.set,ha]

end Word3.Rank.Partition
