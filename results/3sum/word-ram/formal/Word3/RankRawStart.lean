import Word3.RankRawRows

/-! Prepare the shift n^κ from input word 0 and initialize the first segment.
The already built projection menu begins after the fixed register window. -/

namespace Word3.Rank.Raw
open Word3.Ram DotRam
variable {n κ b a j r s w d h q : ℕ} {m u I : Store} {x : Instance}

def power : ℕ → Code
  | 0 => .skip
  | k+1 => .seq (power k) (.atom (.bin 2 .mul 2 1))

def setShift (κ : ℕ) : Code :=
  next (.const 1 0) <| next (.input 1 1) <| next (.const 2 1) <| power κ

def startA (b q : ℕ) : Code :=
  next (.const 3 0) <|
  next (.const 4 b) <|
  next (.const 5 1) <|
  next (.bin 8 .add q 5) <|
  next (.const 16 2) <|
  next (.const 6 4) <|
  next (.const 7 1) <|
  .atom (.input 7 7)

def Same (m u : Store) := ∀ i, 17 ≤ i → u i = m i

theorem Same.trans {v : Store} (h₁ : Same m u) (h₂ : Same u v) : Same m v :=
  fun _ hi => (h₂ _ hi).trans (h₁ _ hi)

theorem Same.put (h : Same m u) (j : ℕ) (hj : j < 17) (v : ℤ) :
    Same m (set u j v) :=
  fun i hi => (set_ne _ _ (by omega)).trans (h i hi)

theorem power_run (I : Store) (r : ℕ) (hs : 3 ≤ s) (h1 : 1 ≤ w)
    (hpow : n^κ ≤ w) (hn : m 1 = n) (hm : m 2 = 1) :
    ∃ out, Run I r s w (power κ) m out (κ*17+1) ∧ out 2 = ↑(n^κ) ∧
      ∀ i, i ≠ 2 → out i = m i := by
  induction κ with
  | zero => exact ⟨m,.skip,by simp [hm],fun _ _ => rfl⟩
  | succ k ih =>
    have hh : n^k ≤ w := by
      by_cases hz : n=0
      · subst n
        cases k <;> simp [h1]
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (Nat.le_succ _)).trans hpow
    obtain ⟨u,run,hu,hf⟩ := ih hh
    have step : Run I r s w (.atom (.bin 2 .mul 2 1)) u (set u 2 (↑(n^(k+1)) : ℤ)) 16 :=
      atom_value (i := .bin 2 .mul 2 1) (z := ↑(n^(k+1))) (by simp [Instr.access];omega)
        (by rw [Instr.value,hu,hf 1 (by decide),hn,Op.eval,pow_succ,Int.natCast_mul])
        (by rw [Int.natAbs_natCast];exact hpow)
    rw [show k.succ*17+1 = (k*17+1)+16+1 by omega]
    have all := Run.seq run step
    exact ⟨_,all,set_same _ _ _,fun i hi => (set_ne _ _ hi).trans (hf _ hi)⟩

theorem setShift_run (I : Store) (hs : 17 ≤ s) (hr : 1 ≤ r) (h1 : 1 ≤ w)
    (hpow : n^κ ≤ w) (hn : I 0 = n) (hnw : n ≤ w) (m : Store) :
    ∃ out, Run I r s w (setShift κ) m out (κ*17+52) ∧ out 1 = n ∧ out 2 = ↑(n^κ) ∧
      out 0 = m 0 ∧ Same m out := by
  let m₁ := set m 1 0
  let m₂ := set m₁ 1 n
  let m₃ := set m₂ 2 1
  have r₁ : Run I r s w (.atom (.const 1 0)) m m₁ 16 :=
    atom_value (i := .const 1 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have r₂ : Run I r s w (.atom (.input 1 1)) m₁ m₂ 16 :=
    atom_value (i := .input 1 1) (z := ↑n) (by simp [Instr.access,m₁];omega)
      (by simp [Instr.value,m₁,hn]) (by rw [Int.natAbs_natCast];exact hnw)
  have r₃ : Run I r s w (.atom (.const 2 1)) m₂ m₃ 16 :=
    atom_value (i := .const 2 1) (z := 1) (by simp [Instr.access];omega)
      rfl (by simpa using h1)
  obtain ⟨u,rr,he,hf⟩ := power_run (m := m₃) (s := s) I r (by omega) h1 hpow
    (by simp [m₃,m₂,Ram.set]) (set_same _ _ _)
  have hd : Same m m₃ := by
    have self : Same m m := fun _ _ => rfl
    exact ((self.put _ (by decide) _).put _ (by decide) _).put _ (by decide) _
  refine ⟨u,?_,?_,he,?_,hd.trans (fun i hi => hf i (by omega))⟩
  · rw [show κ*17+52 = 16+(16+(16+(κ*17+1)+1)+1)+1 by omega]
    have total := Run.seq r₁ (.seq r₂ (.seq r₃ rr))
    exact total
  · rw [hf 1 (by decide)]
    simp [m₃,m₂,Ram.set]
  · rw [hf 0 (by decide)]
    simp [m₃,m₂,m₁,Ram.set]

theorem startA_run (I : Store) (r s w : ℕ) (hs : s ≤ w)
    (hq : 17 ≤ q) (hq' : q < a) (ha : a < s) (hn : I 1 = n)
    (hlen : 2 ≤ r) (hnw : n ≤ w) (hb : b ≤ w)
    (hd : m 0 = d) (hshift : m 2 = κ) (hp : m q = a) :
    ∃ out, Run I r s w (startA b q) m out 135 ∧
      State out d κ 0 b 4 n (a+1) ∧ out 1 = m 1 ∧ Same m out := by
  let u₁ := set m 3 0
  let u₂ := set u₁ 4 b
  let u₃ := set u₂ 5 1
  let u₄ := set u₃ 8 (↑(a+1) : ℤ)
  let u₅ := set u₄ 16 2
  let u₆ := set u₅ 6 4
  let u₇ := set u₆ 7 1
  let u₈ := set u₇ 7 n
  have r₁ : Run I r s w (.atom (.const 3 0)) m u₁ 16 :=
    atom_value (i := .const 3 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have r₂ : Run I r s w (.atom (.const 4 b)) u₁ u₂ 16 :=
    atom_value (i := .const 4 b) (z := ↑b) (by simp [Instr.access];omega) rfl
      (by rw [Int.natAbs_natCast];exact hb)
  have r₃ : Run I r s w (.atom (.const 5 1)) u₂ u₃ 16 :=
    atom_value (i := .const 5 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have self : Same m m := fun _ _ => rfl
  have f₃ : Same m u₃ := ((self.put _ (by decide) _).put _ (by decide) _).put _ (by decide) _
  have r₄ : Run I r s w (.atom (.bin 8 .add q 5)) u₃ u₄ 16 :=
    atom_value (i := .bin 8 .add q 5) (z := ↑(a+1)) (by simp [Instr.access];omega)
      (by rw [Instr.value,f₃ q hq,hp,Op.eval];simp [u₃]) (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.const 16 2)) u₄ u₅ 16 :=
    atom_value (i := .const 16 2) (z := 2) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₆ : Run I r s w (.atom (.const 6 4)) u₅ u₆ 16 :=
    atom_value (i := .const 6 4) (z := 4) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₇ : Run I r s w (.atom (.const 7 1)) u₆ u₇ 16 :=
    atom_value (i := .const 7 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  have r₈ : Run I r s w (.atom (.input 7 7)) u₇ u₈ 16 :=
    atom_value (i := .input 7 7) (z := ↑n) (by simp [Instr.access,u₇];omega)
      (by simp [Instr.value,u₇,hn]) (by rw [Int.natAbs_natCast];exact hnw)
  have f₈ : Same m u₈ := ((((f₃.put _ (by decide) _).put _ (by decide) _).put _
    (by decide) _).put _ (by decide) _).put _ (by decide) _
  refine ⟨u₈,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ (.seq r₆ (.seq r₇ r₈)))))),?_,?_,f₈⟩
  · constructor <;> simp [u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,Ram.set,hd,hshift]
  · simp [u₈,u₇,u₆,u₅,u₄,u₃,u₂,u₁,Ram.set]

end Word3.Rank.Raw
