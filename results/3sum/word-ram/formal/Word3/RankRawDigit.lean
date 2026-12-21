import Word3.RankRaw

/-! One charged digit step. Register 8 points to the next output word.
Registers 10 through 12 hold the unprocessed integer, the unprocessed carry
word and the incoming bit. Signed remainders are reduced only after the
carry correction. -/

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam
variable {p b x c i z a s w : ℕ} [hp : Fact p.Prime] {m : Store}

def next (ins : Instr) (tail : Code) := Code.seq (.atom ins) tail

def digitCode (p : ℕ) : Code :=
  next (.bin 13 .mod 10 4) <|
  next (.bin 10 .div 10 4) <|
  next (.bin 14 .mod 11 16) <|
  next (.bin 11 .div 11 16) <|
  next (.bin 15 .mul 14 4) <|
  next (.bin 13 .add 13 15) <|
  next (.bin 13 .sub 13 12) <|
  next (.copy 12 14) <|
  next (.const 15 p) <|
  next (.bin 13 .mod 13 15) <|
  next (.store 8 13) <|
  next (.bin 8 .add 8 5) <|
  .atom (.bin 9 .sub 9 5)

structure DigState (m : Store) (a b x c i z : ℕ) : Prop where
  base : m 4 = b
  one : m 5 = 1
  ptr : m 8 = ↑(a+i)
  left : m 9 = z
  value : m 10 = ↑(x / b^i)
  carry : m 11 = ↑(c / 2^i)
  prev : m 12 = ↑(previous c i)
  two : m 16 = 2

def Outside (m u : Store) (a n : ℕ) : Prop :=
  ∀ j, (j < 8 ∨ 16 ≤ j) → (j < a ∨ a+n ≤ j) → u j = m j

theorem next_div (x b i : ℕ) :
    (↑(x/b^i) : ℤ) / (b : ℤ) = ↑(x/b^(i+1)) := by
  rw [← Int.natCast_ediv,Nat.div_div_eq_div_mul,pow_succ]

theorem step_run (I : Store) (r : ℕ) (hs : s ≤ w) (hw : p ≤ w)
    (hb : 2 ≤ b) (hp' : 4*b < p) (hx : x ≤ w) (hc : c ≤ w)
    (ha : 17 ≤ a) (hlen : a+i+(z+1) ≤ s) (state : DigState m a b x c i (z+1)) :
    ∃ out, Run I r s w (digitCode p) m out 220 ∧ DigState out a b x c (i+1) z ∧
      Outside m out (a+i) 1 ∧ out (a+i) = ↑(stepInt b x c i : ZMod p).val := by
  let u₁ := set m 13 (digit b x i)
  let u₂ := set u₁ 10 (↑(x/b^(i+1)) : ℤ)
  let u₃ := set u₂ 14 (bit c i)
  let u₄ := set u₃ 11 (↑(c/2^(i+1)) : ℤ)
  let u₅ := set u₄ 15 (↑(b * bit c i) : ℤ)
  let u₆ := set u₅ 13 (↑(digit b x i + b * bit c i) : ℤ)
  let u₇ := set u₆ 13 (stepInt b x c i)
  let u₈ := set u₇ 12 (bit c i)
  let u₉ := set u₈ 15 p
  let v₀ := set u₉ 13 (stepInt b x c i : ZMod p).val
  let v₁ := set v₀ (a+i) (stepInt b x c i : ZMod p).val
  let v₂ := set v₁ 8 (↑(a+(i+1)) : ℤ)
  let v₃ := set v₂ 9 z
  have hbase : b ≠ 0 := by omega
  have hd := digit_lt (show 0 < b by omega) x i
  have hbit := bit_bound c i
  have hprev := previous_bound c i
  have hbbit := Nat.mul_le_mul_left b hbit
  rw [Nat.mul_one] at hbbit
  have r₁ : Run I r s w (.atom (.bin 13 .mod 10 4)) m u₁ 16 :=
    atom_value (i := .bin 13 .mod 10 4) (z := ↑(digit b x i))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,state.value,state.base,hbase,digit,Int.natCast_emod])
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 10 .div 10 4)) u₁ u₂ 16 :=
    atom_value (i := .bin 10 .div 10 4) (z := ↑(x/b^(i+1)))
      (by simp [Instr.access];omega)
      (by simpa [Instr.value,Op.eval,u₁,Ram.set,state.value,state.base,hbase] using next_div x b i)
      (by rw [Int.natAbs_natCast];exact (Nat.div_le_self _ _).trans hx)
  have r₃ : Run I r s w (.atom (.bin 14 .mod 11 16)) u₂ u₃ 16 :=
    atom_value (i := .bin 14 .mod 11 16) (z := ↑(bit c i))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₂,u₁,Ram.set,state.carry,state.two,bit,Int.natCast_emod])
      (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.bin 11 .div 11 16)) u₃ u₄ 16 :=
    atom_value (i := .bin 11 .div 11 16) (z := ↑(c/2^(i+1)))
      (by simp [Instr.access];omega)
      (by simpa [Instr.value,Op.eval,u₃,u₂,u₁,Ram.set,state.carry,state.two] using next_div c 2 i)
      (by rw [Int.natAbs_natCast];exact (Nat.div_le_self _ _).trans hc)
  have r₅ : Run I r s w (.atom (.bin 15 .mul 14 4)) u₄ u₅ 16 :=
    atom_value (i := .bin 15 .mul 14 4) (z := ↑(b*bit c i))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₄,u₃,u₂,u₁,Ram.set,state.base,mul_comm])
      (by rw [Int.natAbs_natCast];omega)
  have r₆ : Run I r s w (.atom (.bin 13 .add 13 15)) u₅ u₆ 16 :=
    atom_value (i := .bin 13 .add 13 15) (z := ↑(digit b x i+b*bit c i))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₅,u₄,u₃,u₂,u₁,Ram.set])
      (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run I r s w (.atom (.bin 13 .sub 13 12)) u₆ u₇ 16 :=
    atom_value (i := .bin 13 .sub 13 12) (z := stepInt b x c i)
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₆,u₅,u₄,u₃,u₂,u₁,Ram.set,state.prev,stepInt])
      (by rw [stepInt,← Int.natCast_mul];omega)
  have r₈ : Run I r s w (.atom (.copy 12 14)) u₇ u₈ 16 :=
    atom_value (i := .copy 12 14) (z := ↑(bit c i)) (by simp [Instr.access];omega)
      (by simp [Instr.value,u₇,u₆,u₅,u₄,u₃,Ram.set]) (by rw [Int.natAbs_natCast];omega)
  have r₉ : Run I r s w (.atom (.const 15 p)) u₈ u₉ 16 :=
    atom_value (i := .const 15 p) (z := ↑p) (by simp [Instr.access];omega)
      rfl (by rw [Int.natAbs_natCast];exact hw)
  have hval : (stepInt b x c i : ZMod p).val < p := ZMod.val_lt _
  have r₁₀ : Run I r s w (.atom (.bin 13 .mod 13 15)) u₉ v₀ 16 :=
    atom_value (i := .bin 13 .mod 13 15) (z := ↑(stepInt b x c i : ZMod p).val)
      (by simp [Instr.access];omega)
      (by simpa [Instr.value,Op.eval,u₉,u₈,u₇,Ram.set,hp.out.ne_zero] using residue (p := p) b x c i)
      (by rw [Int.natAbs_natCast];omega)
  have frame₀ (j) (hj : j < 10 ∨ 16 ≤ j) : v₀ j = m j := by
    have h10 : j ≠ 10 := by omega
    have h11 : j ≠ 11 := by omega
    have h12 : j ≠ 12 := by omega
    have h13 : j ≠ 13 := by omega
    have h14 : j ≠ 14 := by omega
    have h15 : j ≠ 15 := by omega
    simp [v₀,u₉,u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,Ram.set,h10,h11,h12,h13,h14,h15]
  have hptr := (frame₀ 8 (by decide)).trans state.ptr
  have r₁₁ : Run I r s w (.atom (.store 8 13)) v₀ v₁ 16 := by
    have h := atom_value (I := I) (r := r) (s := s) (w := w) (m := v₀)
      (i := .store 8 13) (z := ↑(stepInt b x c i : ZMod p).val)
      (by simp [Instr.access,hptr];omega)
      (by rw [Instr.value];exact set_same _ _ _)
      (by rw [Int.natAbs_natCast];omega)
    simpa only [Instr.dest,hptr,Int.toNat_natCast] using h
  have frame₁ (j) (hj : j ≤ 16) : v₁ j = v₀ j := set_ne _ _ (by omega)
  have frame₂ (j) (hj : j ≤ 16) (h : j ≠ 8) : v₂ j = v₀ j :=
    (set_ne _ _ h).trans (frame₁ j hj)
  have r₁₂ : Run I r s w (.atom (.bin 8 .add 8 5)) v₁ v₂ 16 :=
    atom_value (i := .bin 8 .add 8 5) (z := ↑(a+(i+1))) (by simp [Instr.access];omega)
      (by rw [Instr.value,frame₁ 8 (by decide),frame₁ 5 (by decide),hptr,
        frame₀ 5 (by decide),state.one,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have r₁₃ : Run I r s w (.atom (.bin 9 .sub 9 5)) v₂ v₃ 16 :=
    atom_value (i := .bin 9 .sub 9 5) (z := ↑z) (by simp [Instr.access];omega)
      (by rw [Instr.value,frame₂ 9 (by decide) (by decide),frame₂ 5 (by decide) (by decide),
        frame₀ 9 (by decide),frame₀ 5 (by decide),state.one,state.left,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have frame₃ (j) (hj : j ≤ 16) (h : j ≠ 8) (h' : j ≠ 9) : v₃ j = v₀ j :=
    (set_ne _ _ h').trans (frame₂ j hj h)
  have run := Run.seq r₁ <| Run.seq r₂ <| Run.seq r₃ <| Run.seq r₄ <|
    Run.seq r₅ <| Run.seq r₆ <| Run.seq r₇ <| Run.seq r₈ <| Run.seq r₉ <|
    Run.seq r₁₀ <| Run.seq r₁₁ <| Run.seq r₁₂ r₁₃
  refine ⟨v₃,run,?_,?_,?_⟩
  · constructor
    · rw [frame₃ _ (by decide) (by decide) (by decide),frame₀ _ (by decide),state.base]
    · rw [frame₃ _ (by decide) (by decide) (by decide),frame₀ _ (by decide),state.one]
    · exact (set_ne _ _ (by decide)).trans (set_same _ _ _)
    · exact set_same _ _ _
    · rw [frame₃ _ (by decide) (by decide) (by decide)]
      simp [v₀,u₉,u₈,u₇,u₆,u₅,u₄,u₃,u₂,Ram.set]
    · rw [frame₃ _ (by decide) (by decide) (by decide)]
      simp [v₀,u₉,u₈,u₇,u₆,u₅,u₄,Ram.set]
    · rw [frame₃ _ (by decide) (by decide) (by decide)]
      simp [v₀,u₉,u₈,Ram.set,previous]
    · rw [frame₃ _ (by decide) (by decide) (by decide),frame₀ _ (by decide),state.two]
  · intro j hj hout
    exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (frame₀ _ (by omega))))
  · exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (set_same _ _ _))

end Word3.Rank.Raw
