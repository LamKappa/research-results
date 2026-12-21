import Word3.RankRawProgram

/-! Compute the input digit count by actual divisions. A count of one is
used even for a zero bound. The carry argument is saved in a fixed slot. -/

namespace Word3.Rank.Raw
open Word3.Ram DotRam
variable {x : Instance} {U b d n i r s w q κ h : ℕ} {m : Store}

def divideStep : Code :=
  next (.bin 2 .div 2 3) (.atom (.bin 0 .add 0 4))

def widthCode (b : ℕ) : Code :=
  next (.const 3 4) <|
  next (.bin 2 .mul 2 3) <|
  next (.const 0 1) <|
  next (.const 3 b) <|
  next (.const 4 1) <|
  next (.bin 2 .div 2 3) <|
  .loop 2 divideStep

def saveWidth (b κ q : ℕ) : Code :=
  next (.copy q 0) (.seq (setShift κ) (widthCode b))

structure Count (b U d : ℕ) : Prop where
  lo : d = 0 ∨ b^d ≤ U
  hi : U < b^(d+1)

theorem divide_run (I : Store) (r s w : ℕ) (hs : 17 ≤ s) (hb : 2 ≤ b)
    (hU : U ≤ w) (hw : d+1 ≤ w) (hc : Count b U d)
    (z : ℕ) (hi : i+z=d) (h₀ : m 0 = ↑(i+1)) (h₂ : m 2 = ↑(U/b^(i+1)))
    (h₃ : m 3 = b) (h₄ : m 4 = 1) :
    ∃ out, Run I r s w (.loop 2 divideStep) m out (37*z+3) ∧
      out 0 = ↑(d+1) ∧ Same m out := by
  induction z generalizing i m with
  | zero =>
    have he : i = d := by omega
    subst i
    have hz : m 2 = 0 := by rw [h₂,Nat.div_eq_of_lt hc.hi];rfl
    exact ⟨m,.stop (by omega) hz,h₀,fun _ _ => rfl⟩
  | succ z ih =>
    have hb' : b ≠ 0 := by omega
    have hlead : b^d ≤ U := hc.lo.resolve_left (by omega)
    have hq : b^(i+1) ≤ U := (Nat.pow_le_pow_right (by omega : 0 < b) (by omega)).trans hlead
    have hn : m 2 ≠ 0 := by
      have hp : 0 < U/b^(i+1) := Nat.div_pos hq (Nat.pow_pos (by omega))
      omega
    let u := set m 2 (↑(U/b^(i+1+1)) : ℤ)
    let v := set u 0 (↑(i+1+1) : ℤ)
    have r₁ : Run I r s w (.atom (.bin 2 .div 2 3)) m u 16 :=
      atom_value (i := .bin 2 .div 2 3) (z := ↑(U/b^(i+1+1)))
        (by simp [Instr.access];omega)
        (by simpa [Instr.value,Op.eval,h₂,h₃,hb'] using next_div U b (i+1))
        (by rw [Int.natAbs_natCast];exact (Nat.div_le_self _ _).trans hU)
    have r₂ : Run I r s w (.atom (.bin 0 .add 0 4)) u v 16 :=
      atom_value (i := .bin 0 .add 0 4) (z := ↑(i+1+1))
        (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,u,Ram.set,h₀,h₄])
        (by rw [Int.natAbs_natCast];omega)
    have hs₀ : Same m m := fun _ _ => rfl
    obtain ⟨out,run,he,hf⟩ := ih (m := v) (i := i+1) (by omega) (set_same _ _ _)
      ((set_ne _ _ (by decide)).trans (set_same _ _ _))
      (by simp [v,u,Ram.set,h₃]) (by simp [v,u,Ram.set,h₄])
    have h : Run I r s w divideStep m v 33 := .seq r₁ r₂
    rw [show 37*z.succ+3 = 33+(37*z+3)+4 by omega]
    exact ⟨out,.next (by omega) hn h run,he,((hs₀.put _ (by decide) _).put _ (by decide) _).trans hf⟩

theorem width_run (I : Store) (r s w : ℕ) (hs : 17 ≤ s) (hb : 2 ≤ b)
    (hbw : b ≤ w) (hw : d+1 ≤ w) (hu : 4*U ≤ w) (h4 : 4 ≤ w)
    (hc : Count b (4*U) d) (h₂ : m 2 = U) :
    ∃ out, Run I r s w (widthCode b) m out (37*d+105) ∧
      out 0 = ↑(d+1) ∧ Same m out := by
  let u₁ := set m 3 4
  let u₂ := set u₁ 2 (↑(4*U) : ℤ)
  let u₃ := set u₂ 0 1
  let u₄ := set u₃ 3 b
  let u₅ := set u₄ 4 1
  let u₆ := set u₅ 2 (↑(4*U/b) : ℤ)
  have r₁ : Run I r s w (.atom (.const 3 4)) m u₁ 16 :=
    atom_value (i := .const 3 4) (z := 4) (by simp [Instr.access];omega) rfl (by simpa)
  have r₂ : Run I r s w (.atom (.bin 2 .mul 2 3)) u₁ u₂ 16 :=
    atom_value (i := .bin 2 .mul 2 3) (z := ↑(4*U)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₁,Ram.set,h₂,mul_comm])
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.const 0 1)) u₂ u₃ 16 :=
    atom_value (i := .const 0 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₄ : Run I r s w (.atom (.const 3 b)) u₃ u₄ 16 :=
    atom_value (i := .const 3 b) (z := ↑b) (by simp [Instr.access];omega) rfl
      (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.const 4 1)) u₄ u₅ 16 :=
    atom_value (i := .const 4 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₆ : Run I r s w (.atom (.bin 2 .div 2 3)) u₅ u₆ 16 :=
    atom_value (i := .bin 2 .div 2 3) (z := ↑(4*U/b)) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,u₅,u₄,u₃,u₂,Ram.set,show b ≠ 0 by omega])
      (by rw [Int.natAbs_natCast];exact (Nat.div_le_self _ _).trans hu)
  obtain ⟨out,run,he,hf⟩ := divide_run (m := u₆) (i := 0) I r s w hs hb hu hw hc d
    (by omega) (by simp [u₆,u₅,u₄,u₃,Ram.set]) (by simp [u₆])
    (by simp [u₆,u₅,u₄,Ram.set]) (by simp [u₆,u₅,Ram.set])
  have rr := Run.seq r₁ <| Run.seq r₂ <| Run.seq r₃ <| Run.seq r₄ <| Run.seq r₅ <| Run.seq r₆ run
  have same : Same m m := fun _ _ => rfl
  have fixed : Same m u₆ := (((((same.put _ (by decide) _).put _ (by decide) _).put _
    (by decide) _).put _ (by decide) _).put _ (by decide) _).put _ (by decide) _
  rw [show 37*d+105 = 16+(16+(16+(16+(16+(16+(37*d+3)+1)+1)+1)+1)+1)+1 by omega]
  exact ⟨out,rr,he,fixed.trans hf⟩

theorem saveWidth_run (x : Instance) (hs : s ≤ w) (hq : 17 ≤ q) (hqs : q < s)
    (hb : 2 ≤ b) (hbw : b ≤ w) (hw : d+1 ≤ w) (hu : 4*n^κ ≤ w)
    (hr : inputWords n ≤ w) (hc : Count b (4*n^κ) d) (harg : (m 0).natAbs ≤ w) :
    ∃ out, Run (x.tape n) (inputWords n) s w (saveWidth b κ q) m out (17*κ+37*d+175) ∧
      out 0 = ↑(d+1) ∧ out q = m 0 ∧ ∀ i, q < i → out i = m i := by
  let v := set m q (m 0)
  have rs : Run (x.tape n) (inputWords n) s w (.atom (.copy q 0)) m v 16 :=
    atom_value (i := .copy q 0) (z := m 0) (by simp [Instr.access];omega) rfl harg
  have hinput : inputWords n = 4+5*n := rfl
  obtain ⟨u,ru,_,h₂,_,fu⟩ := setShift_run (r := inputWords n) (κ := κ) (n := n)
    (x.tape n) (by omega : 17 ≤ s) (by omega) (by omega : 1 ≤ w) (by omega) rfl (by omega) v
  obtain ⟨out,rr,he,hf⟩ := width_run (x.tape n) (inputWords n) s w (by omega) hb hbw hw hu
    (by omega) hc h₂
  have hpres := fu.trans hf
  have run := Run.seq rs (Run.seq ru rr)
  rw [show 17*κ+37*d+175 = 16+(κ*17+52+(37*d+105)+1)+1 by omega]
  exact ⟨out,run,he,(hpres _ hq).trans (set_same _ _ _),
    fun i hi => (hpres _ (by omega)).trans (set_ne _ _ hi.ne')⟩

end Word3.Rank.Raw
