import Word3.ColumnPrepare

/-! Build H, D, 6D, the number of original target cells, the target-array
    address and the signed shift using charged short-word operations. -/
namespace Word3.Columns
open Word3.Ram Word3.Kron

variable {x : Instance} {p d h col out ptr K i s w n b κ g : ℕ} [NeZero p]
    {m : Store} {q : Carry.Pattern d}

theorem initial_run (hs : Room s w (d+1) K (cellCount p h x.c) col out)
    (hw : Limits s w n κ b) (hd : m 9 = (d : ℤ)) (hlen : 6*(d+1) ≤ w) :
    ∃ y, Run (x.tape n) (inputWords n) s w (initial b) m y 205 ∧
      y 0 = (base : ℤ) ∧ y 2 = (n : ℤ) ∧ y 16 = (↑(d+1 : ℕ)) ∧ y 17 = 1 ∧
      y 18 = 2 ∧ y 19 = (b : ℤ) ∧ y 20 = (↑(6*(d+1) : ℕ)) ∧ y 25 = 0 ∧
      y 27 = (x.c : ℤ) ∧ y 28 = 1 ∧ Fixed 0 29 m y ∧
      ∀ j, 9 ≤ j → j < 16 → y j = m j := by
  have hlow := hs.low_s
  have hw' := hs.short
  have hinput := hw.input
  have hradix := hw.base
  have hcnt : x.c ≤ cellCount p h x.c := by
    simpa [cellCount] using Nat.mul_le_mul_left x.c (Nat.one_le_pow h p (NeZero.pos p))
  have hspace := hs.answer
  let z₁ := Ram.set m 0 (base : ℤ)
  let z₂ := Ram.set z₁ 17 1
  let z₃ := Ram.set z₂ 18 2
  let z₄ := Ram.set z₃ 19 (b : ℤ)
  let z₅ := Ram.set z₄ 20 6
  let z₆ := Ram.set z₅ 16 (↑(d+1 : ℕ))
  let z₇ := Ram.set z₆ 20 (↑(6*(d+1) : ℕ))
  let z₈ := Ram.set z₇ 25 0
  let z₉ := Ram.set z₈ 2 (n : ℤ)
  let z₁₀ := Ram.set z₉ 26 3
  let z₁₁ := Ram.set z₁₀ 27 (x.c : ℤ)
  let z₁₂ := Ram.set z₁₁ 28 1
  have r₁ : Run (x.tape n) (inputWords n) s w (.atom (.const 0 (base : ℤ))) m z₁ 16 :=
    run_nat (by omega) (by unfold base;omega)
  have r₂ : Run (x.tape n) (inputWords n) s w (.atom (.const 17 1)) z₁ z₂ 16 :=
    run_const (by omega) (by change 1 ≤ w;omega)
  have r₃ : Run (x.tape n) (inputWords n) s w (.atom (.const 18 2)) z₂ z₃ 16 :=
    run_const (by omega) (by change 2 ≤ w;omega)
  have r₄ : Run (x.tape n) (inputWords n) s w (.atom (.const 19 (b : ℤ))) z₃ z₄ 16 :=
    run_nat (by omega) (by omega)
  have r₅ : Run (x.tape n) (inputWords n) s w (.atom (.const 20 6)) z₄ z₅ 16 :=
    run_const (by omega) (by change 6 ≤ w;omega)
  have r₆ : Run (x.tape n) (inputWords n) s w (.atom (.bin 16 .add 9 17)) z₅ z₆ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [Op.eval,z₅,z₄,z₃,z₂,z₁,Ram.set,hd]) (by rw [Int.natAbs_natCast];omega)
  have r₇ : Run (x.tape n) (inputWords n) s w (.atom (.bin 20 .mul 20 16)) z₆ z₇ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [Op.eval,z₆,z₅,Ram.set]) (by rwa [Int.natAbs_natCast])
  have r₈ : Run (x.tape n) (inputWords n) s w (.atom (.const 25 0)) z₇ z₈ 16 :=
    run_const (by omega) (Nat.zero_le _)
  have r₉ : Run (x.tape n) (inputWords n) s w (.atom (.input 2 25)) z₈ z₉ 16 := by
    have hptr : z₈ 25 = 0 := set_same _ _ _
    have hv : Instr.value (x.tape n) z₈ (.input 2 25) = (n : ℤ) := by
      simp [Instr.value,hptr,Instance.tape]
    have hstep : Instr.step (.input 2 25) (x.tape n) z₈ = z₉ := by rw [Instr.step,hv]; rfl
    rw [← hstep]
    apply Run.atom
    · simp only [Instr.access,hptr,inputWords];omega
    · rw [hv,Int.natAbs_natCast];unfold inputWords at hinput;omega
  have r₁₀ : Run (x.tape n) (inputWords n) s w (.atom (.const 26 3)) z₉ z₁₀ 16 :=
    run_const (by omega) (by change 3 ≤ w; omega)
  have r₁₁ : Run (x.tape n) (inputWords n) s w (.atom (.input 27 26)) z₁₀ z₁₁ 16 := by
    have hptr : z₁₀ 26 = 3 := set_same _ _ _
    have hv : Instr.value (x.tape n) z₁₀ (.input 27 26) = (x.c : ℤ) := by
      simp [Instr.value,hptr,Instance.tape]
    have hstep : Instr.step (.input 27 26) (x.tape n) z₁₀ = z₁₁ := by rw [Instr.step,hv];rfl
    rw [← hstep]
    apply Run.atom
    · simp only [Instr.access,hptr,inputWords];omega
    · rw [hv,Int.natAbs_natCast];omega
  have r₁₂ : Run (x.tape n) (inputWords n) s w (.atom (.const 28 1)) z₁₁ z₁₂ 16 :=
    run_const (by omega) (by change 1 ≤ w;omega)
  refine ⟨z₁₂,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq r₅ (.seq r₆ (.seq r₇
    (.seq r₈ (.seq r₉ (.seq r₁₀ (.seq r₁₁ (.seq r₁₂ .skip))))))))))),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,set_same _ _ _,?_,?_⟩
  all_goals
    first
    | (intro i hi
       have hlow : 29 ≤ i := by omega
       simp [z₁₂,z₁₁,z₁₀,z₉,z₈,z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set,
         show i ≠ 28 by omega,show i ≠ 27 by omega,show i ≠ 26 by omega,show i ≠ 2 by omega,
         show i ≠ 25 by omega,show i ≠ 20 by omega,show i ≠ 16 by omega,show i ≠ 19 by omega,
         show i ≠ 18 by omega,show i ≠ 17 by omega,show i ≠ 0 by omega])
    | (intro i hi hj
       simp [z₁₂,z₁₁,z₁₀,z₉,z₈,z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set,
         show i ≠ 28 by omega,show i ≠ 27 by omega,show i ≠ 26 by omega,show i ≠ 2 by omega,
         show i ≠ 25 by omega,show i ≠ 20 by omega,show i ≠ 16 by omega,show i ≠ 19 by omega,
         show i ≠ 18 by omega,show i ≠ 17 by omega,show i ≠ 0 by omega])
    | simp [z₁₂,z₁₁,z₁₀,z₉,z₈,z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set]

end Word3.Columns
