import Word3.Contract

/-! The internal carries are the only enumerated bits. There is no
outgoing carry at the highest digit. Use integer representatives prior
to projection, including when a target digit becomes negative. -/
namespace Word3.Carry

abbrev Pattern (d : Nat) := Fin d → Bool

def atPos {d : Nat} (q : Pattern d) : Nat → Nat
  | 0 => 0
  | i+1 => if h : i < d then (q ⟨i,h⟩).toNat else 0

variable {d b : Nat} {q : Pattern d} {x y z i : Nat}

theorem atPos_le (q : Pattern d) (i : Nat) : atPos q i ≤ 1 := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    simp only [atPos]
    split
    · cases q _ <;> decide
    · exact Nat.zero_le _

@[simp] theorem atPos_last (q : Pattern d) : atPos q (d+1) = 0 := by simp [atPos]

def digit (b x i : Nat) := x / b^i % b

theorem digit_lt (hb : 0 < b) (x i : Nat) : digit b x i < b := Nat.mod_lt _ hb

def delta (b x y z : Nat) (q : Pattern d) (i : Nat) : Int :=
  ↑(digit b x i) + ↑(digit b y i) + ↑(atPos q i) -
    (↑(digit b z i) + ↑b * ↑(atPos q (i+1)))

theorem delta_bound (hb : 0 < b) (x y z : Nat) (q : Pattern d) (i : Nat) :
    (delta b x y z q i).natAbs ≤ 2*b - 1 := by
  have hx := digit_lt hb x i
  have hy := digit_lt hb y i
  have hz := digit_lt hb z i
  have hc := atPos_le q i
  have hm := Nat.mul_le_mul_left b (atPos_le q (i+1))
  rw [Nat.mul_one] at hm
  unfold delta
  rw [← Int.natCast_mul]
  omega

def Track (b x y z : Nat) (q : Pattern d) (i : Nat) :=
  x / b^i + y / b^i + atPos q i = z / b^i

def Exact (b x y z : Nat) (q : Pattern d) : Prop := ∀ i ≤ d, delta b x y z q i = 0

theorem peel (b x i : Nat) :
    digit b x i + b * (x / b^(i+1)) = x / b^i := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact Nat.mod_add_div _ _

theorem step (h : Track b x y z q (i+1)) :
    delta b x y z q i = 0 ↔ Track b x y z q i := by
  have hm := congrArg (b * ·) h
  simp only [Nat.mul_add] at hm
  have hx := peel b x i
  have hy := peel b y i
  have hz := peel b z i
  unfold delta Track
  rw [← Int.natCast_mul]
  omega

def pattern (d b x y : Nat) : Pattern d :=
  fun i => decide (x / b^(i.val+1) + y / b^(i.val+1) < (x+y) / b^(i.val+1))

theorem extra_bit {m : Nat} (hm : 0 < m) (x y : Nat) :
    (x+y)/m ≤ x/m + y/m + 1 := by
  have a := Nat.mod_lt x hm
  have b' := Nat.mod_lt y hm
  have c := Nat.mod_add_div x m
  have e := Nat.mod_add_div y m
  have r : (x+y)/m < x/m + y/m + 1 + 1 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    simp only [Nat.mul_comm _ m, Nat.mul_add, Nat.mul_one]
    omega
  omega

theorem full_pattern (hb : 0 < b) (lt : x+y < b^(d+1)) (i : Nat) (hi : i ≤ d+1) :
    Track b x y (x+y) (pattern d b x y) i := by
  cases i with
  | zero => simp [Track, atPos]
  | succ i =>
    by_cases h : i < d
    · simp only [Track, atPos, h, ↓reduceDIte, pattern, Bool.toNat]
      have lo := Nat.div_add_div_le_add_div (x := x) (y := y) (z := b^(i+1))
      have up := extra_bit (Nat.pow_pos hb (n := i+1)) x y
      by_cases hh : x / b^(i+1) + y / b^(i+1) < (x+y) / b^(i+1) <;> simp [hh] <;> omega
    · have e : i = d := by omega
      subst i
      simp [Track, Nat.div_eq_of_lt lt,
        Nat.div_eq_of_lt (show x < b^(d+1) by omega),
        Nat.div_eq_of_lt (show y < b^(d+1) by omega)]

theorem from_exact (hx : x < b^(d+1)) (hy : y < b^(d+1)) (hz : z < b^(d+1))
    (he : Exact b x y z q) (i : Nat) (hi : i ≤ d+1) : Track b x y z q i := by
  have back (j : Nat) : Track b x y z q (d+1-j) := by
    induction j with
    | zero =>
      simp [Track, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hz]
    | succ j ih =>
      by_cases hj : j ≤ d
      · have h : d+1-j = d+1-(j+1)+1 := by omega
        rw [h] at ih
        exact (step ih).mp (he _ (by omega))
      · rwa [show d+1-(j+1) = d+1-j by omega]
  simpa only [Nat.sub_sub_self hi] using back (d+1-i)

/-- The internal pattern is uniquely determined by a true position pair.
Thus summation across patterns needs no division or deduplication. -/
theorem exact_iff (hb : 0 < b)
    (hx : x < b^(d+1)) (hy : y < b^(d+1)) (hz : z < b^(d+1)) :
    Exact b x y z q ↔ x+y = z ∧ q = pattern d b x y := by
  constructor
  · intro he
    have h := from_exact hx hy hz he
    have hsum : x+y = z := by simpa [Track, atPos] using h 0 (Nat.zero_le _)
    refine ⟨hsum, ?_⟩
    funext i
    have ht := h (i.val+1) (by omega)
    simp only [Track, atPos, i.isLt, ↓reduceDIte, ← hsum] at ht
    unfold pattern
    cases e : q i <;> simp [e, Bool.toNat] at ht ⊢ <;> omega
  · rintro ⟨rfl,rfl⟩ i hi
    exact (step (full_pattern hb hz (i+1) (by omega))).mpr (full_pattern hb hz i (by omega))

end Word3.Carry

namespace Word3.Carry
variable {b n d κ h : Nat} {x : Instance}

def shifted (m : Nat) (x : Int) := (x + (m : Int)).toNat

theorem shifted_eq {t : Int} {m : Nat} (ht : t.natAbs ≤ m) :
    (shifted m t : Int) = t + m := Int.toNat_of_nonneg (by omega)

theorem shifted_bound {t : Int} {m : Nat} (ht : t.natAbs ≤ m) :
    shifted m t ≤ 2*m := by unfold shifted; omega

theorem signed_iff {a b' c : Int} {m : Nat} (hb : 0 < b)
    (hs : 4*m < b^(d+1)) (ha : a.natAbs ≤ m) (hb' : b'.natAbs ≤ m)
    (hc : c.natAbs ≤ m) (q : Pattern d) :
    Exact b (shifted m a) (shifted m b') (shifted (2*m) c) q ↔
       a+b' = c ∧ q = pattern d b (shifted m a) (shifted m b') := by
  have hc' : c.natAbs ≤ 2*m := by omega
  have ax := shifted_bound ha
  have ay := shifted_bound hb'
  have az := shifted_bound hc'
  rw [exact_iff hb (by omega) (by omega) (by omega)]
  have aa := shifted_eq ha
  have ab := shifted_eq hb'
  have ac := shifted_eq hc'
  apply and_congr _ Iff.rfl
  omega

theorem signed_unique (hx : Admissible x n κ h) (hb : 0 < b)
    (hs : 4*n^κ < b^(d+1)) (i : Fin x.a) (j : Fin x.b) (k : Fin x.c) :
    (∃ q : Pattern d, Exact b (shifted (n^κ) (x.A i)) (shifted (n^κ) (x.B j))
        (shifted (2*n^κ) (x.C k)) q ∧
      ∀ q' : Pattern d, Exact b (shifted (n^κ) (x.A i)) (shifted (n^κ) (x.B j))
        (shifted (2*n^κ) (x.C k)) q' → q' = q) ↔ (i,j) ∈ x.pairs k := by
  rw [Instance.mem_pairs]
  simp only [signed_iff hb hs (hx.valuesA i) (hx.valuesB j) (hx.valuesC k)]
  constructor
  · rintro ⟨_, ⟨h,_⟩, _⟩
    exact h
  · intro he
    exact ⟨_, ⟨he,rfl⟩,fun _ hq => hq.2⟩

end Word3.Carry
