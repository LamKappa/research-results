import Word3.RankMenuRun
import Word3.RankProductsRam

/-! From the menu end pointer and the count at that address, prepare the
next loop. All dynamic offsets are computed by the instruction tree. -/

namespace Word3.Rank.ProductsRam
open Word3.Ram DotRam
variable {s w p d n t b q : ℕ} {m : Store}

def initRegs (q b : ℕ) : Code :=
  .seq (.atom (.copy 10 0))
  (.seq (.atom (.const 9 b))
  (.seq (.atom (.const 16 1))
  (.seq (.atom (.load 15 q))
  (.seq (.atom (.bin 14 .add q 16))
  (.seq (.atom (.bin 12 .mul 15 10))
  (.seq (.atom (.bin 12 .add 12 14))
  (.seq (.atom (.bin 13 .sub q 9))
        (.atom (.bin 13 .div 13 10)))))))))

theorem initRegs_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (hq : 17 ≤ q) (hq' : q < b) (hd : 0 < d)
    (hmem : b+t*d+1+n*d+t*n ≤ s) (hm : m 0 = d) (hptr : m q = ↑(b+t*d))
    (hn : m (b+t*d) = n) (hsize : d ≤ w) :
    ∃ out, Run I r s w (initRegs q b) m out 152 ∧
      Args out (b+t*d+1) b (b+t*d+1+n*d) d n t ∧ ∀ j, 17 ≤ j → out j = m j := by
  let a := b+t*d+1
  let u₁ := set m 10 d
  let u₂ := set u₁ 9 b
  let u₃ := set u₂ 16 1
  let u₄ := set u₃ 15 n
  let u₅ := set u₄ 14 a
  let u₆ := set u₅ 12 (↑(n*d) : ℤ)
  let u₇ := set u₆ 12 (↑(a+n*d) : ℤ)
  let u₈ := set u₇ 13 (↑(t*d) : ℤ)
  let u₉ := set u₈ 13 t
  have ht := Nat.le_mul_of_pos_right t hd
  have htn := Nat.le_mul_of_pos_right n hd
  have r₁ : Run I r s w (.atom (.copy 10 0)) m u₁ 16 :=
    atom_value (i := .copy 10 0) (z := ↑d) (by simp [Instr.access];omega) hm
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.const 9 b)) u₁ u₂ 16 :=
    atom_value (i := .const 9 b) (z := ↑b) (by simp [Instr.access];omega)
      rfl (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.const 16 1)) u₂ u₃ 16 :=
    atom_value (i := .const 16 1) (z := 1) (by simp [Instr.access];omega)
      rfl (by simp;omega)
  have stable₃ (j) (hj : 17 ≤ j) : u₃ j = m j := (set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))
  have hq₃ := (stable₃ q hq).trans hptr
  have r₄ : Run I r s w (.atom (.load 15 q)) u₃ u₄ 16 :=
    atom_value (i := .load 15 q) (z := ↑n)
      (by simp [Instr.access,hq₃];omega)
      (by rw [Instr.value,hq₃,Int.toNat_natCast,stable₃ _ (by omega),hn])
      (by rw [Int.natAbs_natCast];omega)
  have hq₄ : u₄ q = ↑(b+t*d) := (set_ne _ _ (by omega)).trans hq₃
  have r₅ : Run I r s w (.atom (.bin 14 .add q 16)) u₄ u₅ 16 :=
    atom_value (i := .bin 14 .add q 16) (z := ↑a)
      (by simp [Instr.access];omega)
      (by rw [Instr.value,hq₄,Op.eval];simp [u₄,u₃,Ram.set,a])
      (by rw [Int.natAbs_natCast];unfold a;omega)
  have r₆ : Run I r s w (.atom (.bin 12 .mul 15 10)) u₅ u₆ 16 :=
    atom_value (i := .bin 12 .mul 15 10) (z := ↑(n*d))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₅,u₄,u₃,u₂,u₁,Ram.set])
      (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run I r s w (.atom (.bin 12 .add 12 14)) u₆ u₇ 16 :=
    atom_value (i := .bin 12 .add 12 14) (z := ↑(a+n*d))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₆,u₅,Ram.set,add_comm])
      (by rw [Int.natAbs_natCast];unfold a;omega)
  have stable₇ (j) (hj : 17 ≤ j) : u₇ j = m j := (set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans (stable₃ _ hj))))
  have r₈ : Run I r s w (.atom (.bin 13 .sub q 9)) u₇ u₈ 16 :=
    atom_value (i := .bin 13 .sub q 9) (z := ↑(t*d))
      (by simp [Instr.access];omega)
      (by rw [Instr.value,stable₇ _ hq,hptr,Op.eval]; simp [u₇,u₆,u₅,u₄,u₃,u₂,Ram.set])
      (by rw [Int.natAbs_natCast];omega)
  have r₉ : Run I r s w (.atom (.bin 13 .div 13 10)) u₈ u₉ 16 :=
    atom_value (i := .bin 13 .div 13 10) (z := ↑t)
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,Ram.set,hd.ne'])
      (by rw [Int.natAbs_natCast];omega)
  refine ⟨u₉,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅
    (.seq r₆ (.seq r₇ (.seq r₈ r₉))))))),?_,?_⟩
  · constructor <;> simp [u₉,u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,Ram.set,a]
  intro j hj
  exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (stable₇ j hj))

end Word3.Rank.ProductsRam
