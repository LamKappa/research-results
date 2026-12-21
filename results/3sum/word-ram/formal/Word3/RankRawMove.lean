import Word3.RankRawStart

namespace Word3.Rank.Raw
open Word3.Ram DotRam
variable {d M b n c a j z q o s w r L D : ℕ} {m I : Store}

def reset (o : ℕ) : Code :=
  next (.const 6 4) <|
  next (.bin 6 .add 6 1) <|
  next (.const 7 o) <|
  .atom (.input 7 7)

def startC (q : ℕ) : Code :=
  .seq (reset 3) <|
    next (.bin 6 .add 6 1) <|
    next (.bin 2 .add 2 2) <|
    .atom (.load 3 q)

def storeCount (q : ℕ) : Code :=
  next (.bin 6 .sub 8 q) <|
  next (.bin 6 .sub 6 5) <|
  next (.bin 7 .div 6 0) <|
  .atom (.store q 7)

theorem reset_run (hs : 17 ≤ s) (hw : s ≤ w) (hr : r ≤ w)
    (hn : m 1 = n) (hnw : 4+n ≤ w) (ho : o < r) (hL : I o = L) (hl : L ≤ w)
    (st : State m d M c b j z a) :
    ∃ out, Run I r s w (reset o) m out 67 ∧ State out d M c b (4+n) L a ∧
      out 1 = n ∧ Same m out := by
  let u₁ := set m 6 4
  let u₂ := set u₁ 6 (↑(4+n) : ℤ)
  let u₃ := set u₂ 7 o
  let u₄ := set u₃ 7 L
  have r₁ : Run I r s w (.atom (.const 6 4)) m u₁ 16 :=
    atom_value (i := .const 6 4) (z := 4) (by simp [Instr.access];omega)
      rfl (by simp;omega)
  have r₂ : Run I r s w (.atom (.bin 6 .add 6 1)) u₁ u₂ 16 :=
    atom_value (i := .bin 6 .add 6 1) (z := ↑(4+n))
      (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₁,Ram.set,hn]) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.const 7 o)) u₂ u₃ 16 :=
    atom_value (i := .const 7 o) (z := ↑o)
      (by simp [Instr.access];omega) rfl (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.input 7 7)) u₃ u₄ 16 :=
    atom_value (i := .input 7 7) (z := ↑L)
      (by simp [Instr.access,u₃];omega)
      (by simp [Instr.value,u₃,hL]) (by rw [Int.natAbs_natCast];omega)
  have same : Same m m := fun _ _ => rfl
  refine ⟨u₄,.seq r₁ (.seq r₂ (.seq r₃ r₄)),?_,?_,
    (((same.put _ (by decide) _).put _ (by decide) _).put _ (by decide) _).put _ (by decide) _⟩
  · constructor <;> simp [u₄,u₃,u₂,u₁,Ram.set,st.width,st.shift,st.bits,st.base,st.one,st.ptr,st.two]
  · simp [u₄,u₃,u₂,u₁,Ram.set,hn]

theorem startC_run (hs : 17 ≤ s) (hw : s ≤ w) (hr : r ≤ w)
    (hn : m 1 = n) (hnw : 4+n+n ≤ w) (ho : 3 < r) (hL : I 3 = L) (hl : L ≤ w)
    (hM : 2*M ≤ w) (hq : 17 ≤ q) (hq' : q < D) (hd : D < s)
    (hptr : m q = D) (hval : m D = o) (hc : o ≤ w)
    (st : State m d M c b j z a) :
    ∃ out, Run I r s w (startC q) m out 118 ∧ State out d (2*M) o b (4+n+n) L a ∧
      out 1 = n ∧ Same m out := by
  obtain ⟨u,rr,hu,h1,hf⟩ := reset_run hs hw hr hn (by omega) ho hL hl st
  let u₁ := set u 6 (↑(4+n+n) : ℤ)
  let u₂ := set u₁ 2 (↑(2*M) : ℤ)
  let u₃ := set u₂ 3 o
  have r₁ : Run I r s w (.atom (.bin 6 .add 6 1)) u u₁ 16 :=
    atom_value (i := .bin 6 .add 6 1) (z := ↑(4+n+n)) (by simp [Instr.access];omega)
      (by rw [Instr.value,hu.input,h1,Op.eval];omega) (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 2 .add 2 2)) u₁ u₂ 16 :=
    atom_value (i := .bin 2 .add 2 2) (z := ↑(2*M)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₁,Ram.set,hu.shift,two_mul]) (by rw [Int.natAbs_natCast];omega)
  have hs₂ : Same m u₂ := (hf.put _ (by decide) _).put _ (by decide) _
  have hq₂ := (hs₂ q hq).trans hptr
  have r₃ : Run I r s w (.atom (.load 3 q)) u₂ u₃ 16 :=
    atom_value (i := .load 3 q) (z := ↑o) (by simp [Instr.access,hq₂];omega)
      (by rw [Instr.value,hq₂,Int.toNat_natCast,hs₂ D (by omega),hval])
      (by rw [Int.natAbs_natCast];omega)
  refine ⟨u₃,.seq rr (.seq r₁ (.seq r₂ r₃)),?_,?_,hs₂.put _ (by decide) _⟩
  · constructor <;> simp [u₃,u₂,u₁,Ram.set,hu.width,hu.base,hu.one,hu.left,hu.ptr,hu.two]
  · simp [u₃,u₂,u₁,Ram.set,h1]

theorem storeCount_run (I : Store) (r : ℕ) (hw : s ≤ w)
    (hq : 17 ≤ q) (hq' : q < D) (hd : D+1+n*d ≤ s) (hpos : 0 < d)
    (hptr : m q = D) (st : State m d M c b j z (D+1+n*d)) :
    ∃ out, Run I r s w (storeCount q) m out 67 ∧ out D = n ∧ out 0 = d ∧
      ∀ i, 17 ≤ i → i ≠ D → out i = m i := by
  let u₁ := set m 6 (↑(1+n*d) : ℤ)
  let u₂ := set u₁ 6 (↑(n*d) : ℤ)
  let u₃ := set u₂ 7 n
  let u₄ := set u₃ D n
  have hn := Nat.le_mul_of_pos_right n hpos
  have r₁ : Run I r s w (.atom (.bin 6 .sub 8 q)) m u₁ 16 :=
    atom_value (i := .bin 6 .sub 8 q) (z := ↑(1+n*d)) (by simp [Instr.access];omega)
      (by rw [Instr.value,st.ptr,hptr,Op.eval];omega) (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 6 .sub 6 5)) u₁ u₂ 16 :=
    atom_value (i := .bin 6 .sub 6 5) (z := ↑(n*d)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₁,Ram.set,st.one])
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.bin 7 .div 6 0)) u₂ u₃ 16 :=
    atom_value (i := .bin 7 .div 6 0) (z := ↑n) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₂,u₁,Ram.set,st.width,hpos.ne'])
      (by rw [Int.natAbs_natCast];omega)
  have h0 : Same m m := fun _ _ => rfl
  have h₃ : Same m u₃ := ((h0.put _ (by decide) _).put _ (by decide) _).put _ (by decide) _
  have hq₃ := (h₃ q hq).trans hptr
  have r₄ : Run I r s w (.atom (.store q 7)) u₃ u₄ 16 := by
    have run := atom_value (i := .store q 7) (m := u₃) (s := s) (w := w) (I := I) (r := r)
      (z := ↑n) (by simp [Instr.access,hq₃];omega) (by rw [Instr.value];exact set_same _ _ _)
      (by rw [Int.natAbs_natCast];omega)
    simpa only [Instr.dest,hq₃,Int.toNat_natCast] using run
  exact ⟨_,.seq r₁ (.seq r₂ (.seq r₃ r₄)),set_same _ _ _,
    (set_ne _ _ (by omega)).trans (by simp [u₃,u₂,u₁,Ram.set,st.width]),
    fun i hi hne => (set_ne _ _ hne).trans (h₃ i hi)⟩

end Word3.Rank.Raw
