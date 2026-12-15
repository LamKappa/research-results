import RealT4.Chips

noncomputable section
namespace RealT4.Machine

/-- State contains only previously read short words, in reverse order, and a real residual. -/
abbrev ReadSt := List ℤ × ℝ
def advance (k bias : ℕ) (H : ℝ) (z : ReadSt) : ReadSt :=
  let p := pop k H z.2
  ((Int.ofNat p.1 - Int.ofNat bias) :: z.1, p.2)
def many (k bias : ℕ) (H : ℝ) (z : ReadSt) : ℕ → ReadSt
  | 0 => z
  | i+1 => advance k bias H (many k bias H z i)

theorem many_shift (k d : ℕ) (H : ℝ) (z : ReadSt) (i : ℕ) :
    many k d H z (i+1) = many k d H (advance k d H z) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (advance k d H) ih

theorem many_spec (k d : ℕ) (H : ℝ) (z : ReadSt) (i : ℕ) :
    (many k d H z i).1 = (read k d H i z.2).reverse ++ z.1 := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    rw [many_shift, ih, read]
    simp [advance, List.append_assoc]

theorem many_range {k d : ℕ} {H : ℝ} {z : ReadSt} (h₀ : 0 ≤ z.2) (h₁ : z.2 < H) (i : ℕ) :
    0 ≤ (many k d H z i).2 ∧ (many k d H z i).2 < H := by
  induction i with
  | zero => exact ⟨h₀,h₁⟩
  | succ i ih =>
    have := pop_spec ih.1 ih.2 k
    exact ⟨this.2.1, this.2.2.1⟩

abbrev ReadIn := (ℕ × ℕ) × (ℕ × ℝ × ℝ)
abbrev ReadLoop := ReadIn × ℕ × ReadSt

def advanceP : Code ReadLoop ReadSt :=
  .bind (.seq (.gate (.pair (.fst (.fst L)) (.pair (.fst (.snd (.snd L))) (.snd state)))) extract)
    (.gate (.pair (.cons (.diff (.fst R) (.snd (.fst (.fst L))))
        (.fst (.snd (.snd L)))) (.snd R)))

def readP : Code ReadIn (List ℤ) :=
  .seq (.loop (.fst R) (.pair .nil (.snd (.snd R))) advanceP) (.gate L)

theorem readP_runs {M k l bias : ℕ} {r H : ℝ} (hk : k ≤ M) (hl : l ≤ M) (hc : 2^k ≤ M)
    (h₀ : 0 ≤ r) (h₁ : r < H) :
    Runs M readP ((k,bias),l,H,r) (read k bias H l r).reverse (40+l*(80+k*80)) := by
  let v := many k bias H ([],r)
  apply Runs.seq (y:=v l) (a:=30+l*(80+k*80)) (b:=3)
  · apply Runs.loop v (fun _ => 77+k*80)
    · rfl
    · exact hl
    · rfl
    · simp [Gate.safe]
    · simp [Gate.safe]
    · intro i _
      have hi : 0 ≤ (v i).2 ∧ (v i).2 < H := many_range (z:=([],r)) h₀ h₁ i
      apply Runs.bind (y:=pop k H (v i).2) (a:=40+k*80) (b:=32)
      · apply Runs.seq (y:=(k,H,(v i).2)) (a:=23) (b:=12+k*80)
        · exact .gate rfl (by simp [Gate.safe]) (by decide)
        · exact extract_runs hk hc hi.1 hi.2
        · omega
      · exact .gate rfl (by simp [Gate.safe]) (by decide)
      · omega
    · simp [Gate.size, Nat.add_right_comm]
  · refine .gate ?_ (by simp [Gate.safe]) (by decide)
    change (v l).1 = _
    simp [v,many_spec]
  · omega

def powerP : Code ℕ ℕ :=
  .loop .arg (.lit 1) (.gate (.nat .add state state))

theorem powerP_runs {M k : ℕ} (hk : k ≤ M) (hc : 2^k ≤ M) :
    Runs M powerP k (2^k) (5+k*10) := by
  apply Runs.loop (fun i => 2^i) (fun _ => 7)
  · rfl
  · exact hk
  · simp [Gate.val]
  · trivial
  · have : 0 < 2^k := by positivity
    exact show 1 ≤ M by omega
  · intro i hi
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    rw [pow_succ] at hb
    refine .gate ?_ ?_ (by decide)
    · change 2^i + 2^i = 2^(i+1)
      rw [pow_succ]; omega
    · simp [Gate.safe, Gate.val, Arith.act]; omega
  · simp [Gate.size]

end RealT4.Machine
