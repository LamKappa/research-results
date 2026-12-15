import RealT4.RAM
import RealT4.Signed

noncomputable section
namespace RealT4.Machine

abbrev L {X Y : Type} [Fmt X] [Fmt Y] : Gate (X × Y) X := .fst .arg
abbrev R {X Y : Type} [Fmt X] [Fmt Y] : Gate (X × Y) Y := .snd .arg
abbrev state {X Y : Type} [Fmt X] [Fmt Y] : Gate (X × ℕ × Y) Y := .snd R

def shift : Code (ℕ × ℝ) ℝ := .loop L R (.gate (.add state state))

theorem shift_runs {M k : ℕ} (x : ℝ) (hk : k ≤ M) :
    Runs M shift (k,x) (sh k x) (6 + k*10) := by
  apply Runs.loop (fun i => sh i x) (fun _ => 7)
  · rfl
  · exact hk
  · rfl
  · simp [Gate.safe]
  · simp [Gate.safe]
  · intro i _
    exact .gate rfl (by simp [Gate.safe]) (by decide)
  · simp [Gate.size]

abbrev PopIn := ℕ × ℝ × ℝ
abbrev PopSt := PopIn × ℕ × (ℕ × ℝ)

def nextBit : Gate PopSt (ℕ × ℝ) :=
  let H := Gate.fst (Gate.snd (L : Gate PopSt PopIn))
  let x := Gate.snd (state : Gate PopSt (ℕ × ℝ))
  let w := Gate.fst (state : Gate PopSt (ℕ × ℝ))
  let d := Gate.add x x
  let a := Gate.nat .add w w
  .branch (.lt d H) (.pair a d) (.pair (.nat .add a (.lit 1)) (.sub d H))

def extract : Code PopIn (ℕ × ℝ) :=
  .loop L (.pair (.lit 0) (.snd R)) (.gate nextBit)

theorem nextBit_val (x : PopIn) (i : ℕ) (s : ℕ × ℝ) :
    nextBit.val (x,i,s) = popBit x.2.1 s := by
  change (if decide (s.2+s.2 < x.2.1) then (s.1+s.1,s.2+s.2)
    else (s.1+s.1+1,s.2+s.2-x.2.1)) = _
  simp [popBit]

theorem extract_runs {M k : ℕ} {H x : ℝ} (hk : k ≤ M) (hc : 2^k ≤ M)
    (hx : 0 ≤ x) (ht : x < H) :
    Runs M extract (k,H,x) (pop k H x) (12 + k*80) := by
  apply Runs.loop (fun i => pop i H x) (fun _ => 77)
  · rfl
  · exact hk
  · rfl
  · simp [Gate.safe]
  · simp [Gate.safe]
  · intro i hi
    refine .gate (nextBit_val _ _ _) ?_ (by decide)
    have wi := (pop_spec hx ht i).1
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    rw [pow_succ] at hb
    simp [nextBit, Gate.safe, Gate.val, Arith.act]
    split <;> omega
  · simp [Gate.size]

abbrev ThSt := (ℕ × ℕ × ℝ) × ℕ × (ℝ × ℝ)
def nextThreshold : Code ThSt (ℝ × ℝ) :=
  .bind (.seq (.gate (.pair (.fst L) (.fst state))) shift)
    (.gate (.pair (.add R R) (.add (.snd (.snd (.snd L))) R)))
def makeThresholds : Code (ℕ × ℕ × ℝ) (ℝ × ℝ) :=
  .loop (.fst R) (.pair (.snd R) (.sub (.snd R) (.snd R))) nextThreshold

theorem makeThresholds_runs {M b l : ℕ} (δ : ℝ) (hb : b ≤ M) (hl : l ≤ M) :
    Runs M makeThresholds (b,l,δ) (thresholds b δ l) (20 + l*(50 + b*10)) := by
  apply Runs.loop (fun i => thresholds b δ i) (fun _ => 47 + b*10)
  · rfl
  · exact hl
  · simp [Gate.val, thresholds]
  · simp [Gate.safe]
  · simp [Gate.safe]
  · intro i _
    apply Runs.bind (a := 15 + 6 + b*10) (b := 20) (y := sh b (thresholds b δ i).1)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 14))
        (shift_runs (k:=b) (thresholds b δ i).1 hb) (by simp; omega)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · omega
  · simp [Gate.size, Nat.add_right_comm]

end RealT4.Machine
