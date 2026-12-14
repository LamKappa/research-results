import RealT4.Base

/-!
A signed streaming decoder. The computational definitions use no
multiplication on reals. All large integers in the specifications are ghost quantities.
-/
noncomputable section
namespace RealT4

/-- Exact real doubling. -/
def sh (k : ℕ) (x : ℝ) : ℝ := Nat.rec x (fun _ y => y + y) k

@[simp] theorem sh_zero (x : ℝ) : sh 0 x = x := rfl
theorem sh_succ (k : ℕ) (x : ℝ) : sh (k+1) x = sh k x + sh k x := rfl

theorem sh_spec (k : ℕ) (x : ℝ) : sh k x = 2^k * x := by
  induction k with
  | zero => simp
  | succ k ih => rw [sh_succ, ih, pow_succ]; ring

/-- Extract one bit. H stays fixed during all iterations. -/
def popBit (H : ℝ) (s : ℕ × ℝ) : ℕ × ℝ :=
  let d := s.2 + s.2
  if d < H then (s.1 + s.1, d) else (s.1 + s.1 + 1, d-H)

def pop (k : ℕ) (H x : ℝ) : ℕ × ℝ :=
  Nat.rec (0,x) (fun _ s => popBit H s) k

@[simp] theorem pop_zero (H x : ℝ) : pop 0 H x = (0,x) := rfl
theorem pop_succ (k : ℕ) (H x : ℝ) :
    pop (k+1) H x = popBit H (pop k H x) := rfl

theorem pop_spec {H x : ℝ} (hx : 0 ≤ x) (ht : x < H) (k : ℕ) :
    (pop k H x).1 < 2^k ∧ 0 ≤ (pop k H x).2 ∧ (pop k H x).2 < H ∧
    2^k * x = ((pop k H x).1 : ℝ) * H + (pop k H x).2 := by
  induction k with
  | zero => simp [hx, ht]
  | succ k ih =>
    obtain ⟨hw, hlo, hhi, he⟩ := ih
    rw [pop_succ, popBit, pow_succ, pow_succ]
    split
    · simp only [Nat.cast_add]
      refine ⟨by omega, by linarith, by assumption, ?_⟩
      linarith
    · simp only [Nat.cast_add, Nat.cast_one]
      refine ⟨by omega, by linarith, by linarith, ?_⟩
      linarith

theorem pop_unique {H x y : ℝ} {k d : ℕ}
    (hx : 0 ≤ x) (ht : x < H) (hy : 0 ≤ y) (hu : y < H)
    (eq : 2^k * x = (d : ℝ) * H + y) :
    pop k H x = (d,y) := by
  obtain ⟨_, hl, hh, he⟩ := pop_spec hx ht k
  have pos : 0 < H := lt_of_le_of_lt hx ht
  have eqd : (pop k H x).1 = d := by
    rcases lt_trichotomy (pop k H x).1 d with h|h|h
    · have h' : ((pop k H x).1 : ℝ) + 1 ≤ d := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right h' pos.le
      linarith
    · exact h
    · have h' : (d : ℝ) + 1 ≤ (pop k H x).1 := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right h' pos.le
      linarith
  rw [eqd] at he
  exact Prod.ext eqd (by dsimp; linarith)

/-- δ-scaled evaluation of the digits listed high to low. Used in proofs only. -/
def val (k : ℕ) : List ℤ → ℝ
  | [] => 0
  | z :: ds => (z : ℝ) * (2:ℝ)^(k*ds.length) + val k ds

def good (k : ℕ) (ds : List ℤ) : Prop := ∀ z ∈ ds, 0 ≤ z ∧ z < (2:ℤ)^k

theorem val_range {k : ℕ} {ds : List ℤ} (hg : good k ds) :
    0 ≤ val k ds ∧ val k ds < (2:ℝ)^(k*ds.length) := by
  induction ds with
  | nil => simp [val]
  | cons z ds ih =>
    obtain ⟨h0,h1⟩ := hg z (by simp)
    obtain ⟨hl,hh⟩ := ih (fun w hw => hg w (by simp [hw]))
    have hz : (0:ℝ) ≤ z := by exact_mod_cast h0
    have hr : (z:ℝ) + 1 ≤ 2^k := by exact_mod_cast (Int.add_one_le_of_lt h1)
    rw [val, List.length_cons, Nat.mul_succ, pow_add, mul_comm ((2:ℝ)^(k*ds.length))]
    constructor
    · positivity
    · have := mul_le_mul_of_nonneg_right hr (show (0:ℝ) ≤ 2^(k*ds.length) by positivity)
      linarith

/-- An unsigned read followed by subtraction of a short integer bias. -/
def read (k bias : ℕ) (H : ℝ) : ℕ → ℝ → List ℤ
  | 0, _ => []
  | l+1, r =>
    let p := pop k H r
    (Int.ofNat p.1 - Int.ofNat bias) :: read k bias H l p.2

theorem read_spec (k bias : ℕ) (ds : List ℤ) (hg : good k ds)
    (a : ℝ) (ha : 0 < a) :
    read k bias (a * 2^(k*ds.length)) ds.length (a * val k ds) =
    ds.map (fun z => z - (bias:ℤ)) := by
  induction ds generalizing a with
  | nil => rfl
  | cons z ds ih =>
    have hg' : good k ds := fun w hw => hg w (by simp [hw])
    obtain ⟨hl,hh⟩ := val_range hg
    obtain ⟨gl,gh⟩ := val_range hg'
    have hz := (hg z (by simp)).1
    let H := a * (2:ℝ)^(k*(z :: ds).length)
    let b := a * (2:ℝ)^k
    have hb : 0 < b := by unfold b; positivity
    have shift : H = b * 2^(k*ds.length) := by
      unfold H b
      rw [List.length_cons, Nat.mul_succ, pow_add]
      ring
    have popEq : pop k H (a * val k (z :: ds)) = (z.toNat, b * val k ds) := by
      apply pop_unique (H:=H) (by positivity) (mul_lt_mul_of_pos_left hh ha) (by positivity)
      · rw [shift]; exact mul_lt_mul_of_pos_left gh hb
      · rw [val, shift, ← Int.cast_natCast, Int.toNat_of_nonneg hz]
        unfold b
        ring
    change read k bias H (ds.length+1) _ = _
    rw [read, popEq]
    dsimp only [List.map]
    rw [show Int.ofNat z.toNat = z from Int.toNat_of_nonneg hz, shift, ih hg' b hb]
    rfl

end RealT4
