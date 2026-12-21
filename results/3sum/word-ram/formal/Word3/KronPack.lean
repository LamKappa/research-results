import Word3.KronWidth

/-! Explicit digit decoding and two contiguous high-memory layouts.
    These specify the input interface to a transform call. They are not
    algorithms for generating the caller's input values. -/

namespace Word3.Kron

open Word3.Ram

variable {R d N a b c X Y w : ℕ} {x y : Vec R d}

def digits (hR : 0 < R) : (d : ℕ) → ℕ → Index R d
  | 0, _ => fun i => Fin.elim0 i
  | k+1, q => Fin.snoc (digits hR k (q % R^k))
      ⟨(q / R^k) % R, Nat.mod_lt _ hR⟩

theorem offset_digits (hR : 0 < R) {i : ℕ} (hi : i < R^d) :
    offset (digits hR d i) = i := by
  induction d generalizing i with
  | zero =>
    simp [offset] at hi ⊢
    omega
  | succ d ih =>
    rw [digits, offset_snoc, ih (Nat.mod_lt _ (Nat.pow_pos hR))]
    have hdiv : i / R^d < R := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hR)]
      rwa [Nat.pow_succ'] at hi
    simp only [Nat.mod_eq_of_lt hdiv]
    rw [Nat.mul_comm _ (R^d)]
    exact Nat.mod_add_div _ _

theorem digits_offset (hR : 0 < R) (i : Index R d) :
    digits hR d (offset i) = i :=
  (asFin_bijective hR d).1 (Fin.ext (offset_digits hR (offset_lt i)))

def compact (N : ℕ) := 16+3*N

theorem compact_layout (N : ℕ) : Layout (compact N) 16 (16+N) (16+2*N) N := by
  constructor <;> first | (unfold Segment compact; omega) | (unfold Separate; omega)

/-- Zero-initialized scratch and low temporaries. -/
def pack (hR : 0 < R) (x y : Vec R d) : Store :=
  fun i =>
    if i = 0 then (d : ℤ)
    else if i = 1 then 16
    else if i = 2 then (↑(16+R^d : ℕ))
    else if i = 3 then (↑(16+2*R^d : ℕ))
    else if 16 ≤ i ∧ i < 16+R^d then x (digits hR d (i-16))
    else if 16+R^d ≤ i ∧ i < 16+2*R^d then y (digits hR d (i-(16+R^d)))
    else 0

theorem pack_controls (hR : 0 < R) (x y : Vec R d) :
    Controls (pack hR x y) d 16 (16+R^d) (16+2*R^d) := by simp [Controls, pack]

theorem pack_left (hR : 0 < R) (x y : Vec R d) : Placed (pack hR x y) 16 x := by
  intro i
  have hi := offset_lt i
  unfold pack
  split_ifs <;> first | omega | simp [digits_offset]

theorem pack_right (hR : 0 < R) (x y : Vec R d) : Placed (pack hR x y) (16+R^d) y := by
  intro i
  have hi := offset_lt i
  unfold pack
  split_ifs <;> first | omega | simp [digits_offset]

theorem fit_depth (hR : 1 < R) (d : ℕ) : d ≤ R^d :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hR _)

theorem pack_fits (hR : 1 < R) (h : 0 < R) (hc : compact (R^d) ≤ w)
    (hx : Bounded x X) (hy : Bounded y Y) (hX : X ≤ w) (hY : Y ≤ w) :
    Fits w (pack h x y) := by
  intro i
  have hd := fit_depth hR d
  unfold compact at hc
  unfold pack
  split_ifs
  · rw [Int.natAbs_natCast]; omega
  · change 16 ≤ w; omega
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · exact (hx _).trans hX
  · exact (hy _).trans hY
  · exact Nat.zero_le _

def singleSpace (N : ℕ) := 16+2*N

def packSingle (hR : 0 < R) (x : Vec R d) : Store :=
  fun i =>
    if i = 0 then (d : ℤ)
    else if i = 1 then 16
    else if i = 3 then (↑(16+R^d : ℕ))
    else if 16 ≤ i ∧ i < 16+R^d then x (digits hR d (i-16))
    else 0

theorem packSingle_placed (hR : 0 < R) (x : Vec R d) : Placed (packSingle hR x) 16 x := by
  intro i
  have hi := offset_lt i
  unfold packSingle
  split_ifs <;> first | omega | simp [digits_offset]

theorem packSingle_fits (hR : 1 < R) (h : 0 < R) (hc : singleSpace (R^d) ≤ w)
    (hx : Bounded x X) (hX : X ≤ w) :
    Fits w (packSingle h x) := by
  intro i
  have hd := fit_depth hR d
  unfold singleSpace at hc
  unfold packSingle
  split_ifs
  · rw [Int.natAbs_natCast]; omega
  · change 16 ≤ w; omega
  · rw [Int.natAbs_natCast]; omega
  · exact (hx _).trans hX
  · exact Nat.zero_le _

end Word3.Kron
