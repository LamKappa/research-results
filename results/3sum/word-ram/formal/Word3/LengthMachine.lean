import Word3.QuickSum

/-! Binary lengths and other fixed-base logarithms use repeated division. -/
set_option autoImplicit false
namespace Word3.Ram.Length

variable {D : Device} {m : Store} {b i a w n : ℕ}

def size (b n : ℕ) := if n=0 then 0 else Nat.log b n + 1

theorem below (b n : ℕ) : size b n ≤ n := by
  unfold size
  split
  · omega
  · rename_i h;exact Nat.log_lt_self b h

theorem width (hb : 2 ≤ b) (n : ℕ) : size b n ≤ n.log2+1 := by
  have h : Nat.log b n ≤ Nat.log 2 n :=
    Nat.log_antitone_left (by decide : 2 ∈ Set.Ioi (1:ℕ)) (show b ∈ Set.Ioi 1 from
      Nat.lt_of_lt_of_le (by decide) hb) hb
  rw [Nat.log2_eq_log_two]
  unfold size
  split <;> omega

theorem advance (hb : 2 ≤ b) (hn : n ≠ 0) : size b n = size b (n/b)+1 := by
  by_cases lo : n < b
  · simp [size,Nat.log_of_lt lo,Nat.div_eq_of_lt lo,hn]
  · have ne : n/b ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
    rw [size,size,ite_eq_right hn,ite_eq_right ne,Nat.log_of_one_lt_of_le hb (by omega : b ≤ n)]

theorem upper (hb : 2 ≤ b) (n : ℕ) : Nat.clog b n = size b (n-1) := by
  by_cases t : n ≤ 1
  · rw [Nat.clog_of_right_le_one t,Nat.sub_eq_zero_of_le t];rfl
  have h := Nat.pow_log_le_self b (show n-1 ≠ 0 by omega)
  have g : n-1 < b^(Nat.log b (n-1)+1) := Nat.lt_pow_succ_log_self hb (n-1)
  rw [size,ite_eq_right (show n-1 ≠ 0 by omega)]
  exact le_antisymm ((Nat.clog_le_iff_le_pow hb).mpr (by omega))
    (Nat.lt_of_not_ge (fun hh => by have := (Nat.clog_le_iff_le_pow hb).mp hh;omega))

def step (a : ℕ) :=
  Code.seq (.atom (.bin (a+1) .div (a+1) (a+2))) (.atom (.bin a .add a (a+3)))

def measure (a b : ℕ) :=
  Code.seq (.atom (.const a 0)) (.seq (.atom (.const (a+2) b))
    (.seq (.atom (.const (a+3) 1)) (.loop (a+1) (step a))))

theorem loop {m : Store} {i n : ℕ} (hs : a+3 < D.words) (hb : 2 ≤ b) (hn : n ≤ D.limit)
    (hi : i+size b n ≤ D.limit) (h0 : m a = i) (h1 : m (a+1) = n)
    (h2 : m (a+2) = b) (h3 : m (a+3) = 1) :
    ∃ u, Run D.input D.length D.words D.limit (.loop (a+1) (step a)) m u
      (3+37*size b n) ∧ Keep m u a (a+4) ∧ u a = ((i+size b n:ℕ):ℤ) := by
  by_cases hz : n=0
  · subst n
    simp only [size,↓reduceIte,Nat.mul_zero,Nat.add_zero]
    exact ⟨m,.stop (by omega) h1,Keep.refl _ _ _,h0⟩
  have dec := advance hb hz
  have lt : n/b < n := Nat.div_lt_self (by omega) hb
  let y := set m (a+1) (n/b:ℕ)
  let z := set y a ((i+1:ℕ):ℤ)
  have v₁ : (Instr.bin (a+1) .div (a+1) (a+2)).value D.input m = ((n/b:ℕ):ℤ) := by
    simp [Instr.value,Op.eval,h1,h2,show b ≠ 0 by omega,Int.natCast_ediv]
  have v₂ : (Instr.bin a .add a (a+3)).value D.input y = ((i+1:ℕ):ℤ) := by
    simp [Instr.value,Op.eval,y,set,h0,h3]
  have run₁ : Run D.input D.length D.words D.limit
      (.atom (.bin (a+1) .div (a+1) (a+2))) m y 16 := by
    have v := Run.atom (m:=m) (input:=D.input)
      (show (Instr.bin (a+1) .div (a+1) (a+2)).access D.words D.length m by
        simp [Instr.access];omega)
      (by rw [v₁,Int.natAbs_natCast];exact lt.le.trans hn : (Instr.value D.input m (.bin (a+1) .div (a+1) (a+2))).natAbs ≤ D.limit)
    simpa only [Instr.step,Instr.dest,v₁] using v
  have run₂ : Run D.input D.length D.words D.limit (.atom (.bin a .add a (a+3))) y z 16 := by
    have v := Run.atom (m:=y) (input:=D.input)
      (show (Instr.bin a .add a (a+3)).access D.words D.length y by simp [Instr.access];omega)
      (by rw [v₂,Int.natAbs_natCast];omega : (Instr.value D.input y (.bin a .add a (a+3))).natAbs ≤ D.limit)
    simpa only [Instr.step,Instr.dest,v₂] using v
  obtain ⟨u,h,ku,eu⟩ := loop (m:=z) (i:=i+1) (n:=n/b) hs hb (by omega) (by omega)
    (set_same ..) ((set_ne _ _ (by omega)).trans (set_same ..))
    (by simp [z,y,set,h2]) (by simp [z,y,set,h3])
  rw [show 3+37*size b n=16+16+1+(3+37*size b (n/b))+4 by omega]
  exact ⟨u,.next (by omega) (by omega) (.seq run₁ run₂) h,
    ((Keep.store m _ (by omega) (by omega)).trans (Keep.store y _ le_rfl (by omega))).trans ku,
    by omega⟩
termination_by n

end Word3.Ram.Length
