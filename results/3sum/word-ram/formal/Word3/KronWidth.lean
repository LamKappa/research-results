import Word3.KronBatch

/-!
Coefficient and address bounds. An input guarantee R^d ≤ N^c suffices to
give a word exponent independent of d. The exponent tracks the two source
growth factors and the output growth factor separately.
-/

namespace Word3.Kron

open Word3.Ram

variable {R d H V a s w r N c u v : ℕ} {M A B C : Mat R} {I m : Store}

def magnitude (M : Mat R) :=
  max 1 (Finset.univ.sup fun i => Finset.univ.sup fun j => (M i j).natAbs)

theorem magnitude_bound (M : Mat R) : CoeffBound M (magnitude M) := by
  refine ⟨le_max_left _ _, ?_⟩
  intro i j
  have hx : (M i j).natAbs ≤ Finset.univ.sup (fun j => (M i j).natAbs) :=
    Finset.le_sup (f := fun j => (M i j).natAbs) (Finset.mem_univ j)
  exact hx.trans ((Finset.le_sup (f := fun i =>
    Finset.univ.sup fun j => (M i j).natAbs) (Finset.mem_univ i)).trans (le_max_right _ _))

theorem magnitude_le (h : CoeffBound M H) : magnitude M ≤ H :=
  max_le h.1 (Finset.sup_le fun i _ => Finset.sup_le fun j _ => h.2 i j)

theorem prefix_bound (hm : CoeffBound M H) (hc : Capped m a R V)
    (i : Fin R) (js : List (Fin R)) :
    ((js.map fun j => M i j * m (a+j.val)).sum).natAbs ≤ js.length * (H*V) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (js.length*(H*V))]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (hm.2 _ _) (hc _ j.isLt)) ih

/-- Each initial segment of the actual dot-product code computes a bounded
    partial sum. This bound does not grow when a larger address space is used. -/
theorem dot_prefix_run (hs : Segment s a R) (hsw : s ≤ w) (hcoef : CoeffBound M H)
    (hH : H ≤ w) (hV : V ≤ w) (hc : Capped m a R V) (ha : m 11 = (a : ℤ))
    (hacc : R*H*V ≤ w) (hi : m 10 = 0) (i : Fin R) (js : List (Fin R))
    (hj : js.length ≤ R) :
    ∃ n, Run I r s w (dot M i js) m n (104*js.length+1) ∧
      n 10 = (js.map fun j => M i j * m (a+j.val)).sum ∧
      (n 10).natAbs ≤ R*H*V ∧ DotFrame m n := by
  have ht : js.length*(H*V) ≤ R*H*V := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hj
  obtain ⟨n, hr, hv, hf⟩ := dot_run (I := I) (r := r)
    hs hsw hcoef hH hV hc ha i js (by simpa [hi] using ht.trans hacc)
  rw [hi, zero_add] at hv
  exact ⟨n, hr, hv, by rw [hv]; exact (prefix_bound hcoef hc i js).trans ht, hf⟩

def bits (k : ℕ) := k.log2+1

theorem fixed_le (hN : 2 ≤ N) (k : ℕ) : k ≤ N^bits k :=
  Nat.lt_log2_self.le.trans (Nat.pow_le_pow_left hN _)

theorem length_power (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (R : ℕ) :
    R^d ≤ N^(2*(bits R*c)) := by
  have hR := fixed_le (le_refl 2) R
  have ht : 2^(N.log2+1) ≤ N^2 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.log2_self_le (by omega)) hN
  calc
    _ ≤ (2^bits R)^d := Nat.pow_le_pow_left hR d
    _ ≤ (2^bits R)^(c*(N.log2+1)) := Nat.pow_le_pow_right (by exact Nat.two_pow_pos _) hd
    _ = (2^(N.log2+1))^(bits R*c) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, show bits R * (c*(N.log2+1)) =
        (N.log2+1)*(bits R*c) by ring]
    _ ≤ (N^2)^(bits R*c) := Nat.pow_le_pow_left ht _
    _ = _ := (Nat.pow_mul _ _ _).symm

def growthExp (c H : ℕ) := c * (bits H + 1)

theorem growth_le (hR : 1 < R) (hn : R^d ≤ N^c) (H : ℕ) :
    growth R H d ≤ N^growthExp c H := by
  calc
    _ ≤ (R^(bits H+1))^d := by
      apply Nat.pow_le_pow_left
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (fixed_le hR H)
    _ = (R^d)^(bits H+1) := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (N^c)^(bits H+1) := Nat.pow_le_pow_left hn _
    _ = _ := (Nat.pow_mul _ _ _).symm

def resultExp (c u v HA HB HC : ℕ) :=
  (u+growthExp c HA) + (v+growthExp c HB) + growthExp c HC

theorem output_le {HA HB HC X Y : ℕ} (hR : 1 < R) (hn : R^d ≤ N^c)
    (hx : X ≤ N^u) (hy : Y ≤ N^v) :
    (X * growth R HA d) * (Y * growth R HB d) * growth R HC d ≤
      N^resultExp c u v HA HB HC := by
  rw [resultExp, Nat.pow_add, Nat.pow_add N (u+growthExp c HA),
    Nat.pow_add N u, Nat.pow_add N v]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx (growth_le hR hn _))
    (Nat.mul_le_mul hy (growth_le hR hn _))) (growth_le hR hn _)

/-- Independent of vector length, input words, table entries at runtime,
    and the alignment of the caller's buffers. -/
def wordExp (A B C : Mat R) (c u v : ℕ) :=
  5 + c + bits R + bits (magnitude A) + bits (magnitude B) + bits (magnitude C) +
    bits (batch A B C).size + resultExp c u v (magnitude A) (magnitude B) (magnitude C)

theorem wordExp_pos (A B C : Mat R) (c u v : ℕ) : 0 < wordExp A B C c u v := by
  unfold wordExp
  omega

theorem compact_size (hN : 2 ≤ N) (hn : R^d ≤ N^c) :
    16+3*R^d ≤ N^(5+c) := by
  have hpow := Nat.one_le_pow c N (by omega)
  have hc := Nat.mul_le_mul_right (N^c) (Nat.pow_le_pow_left hN 5)
  rw [Nat.pow_add]
  omega

theorem batch_caps {X Y : ℕ} (hN : 2 ≤ N) (hR : 1 < R) (hn : R^d ≤ N^c)
    (hx : X ≤ N^u) (hy : Y ≤ N^v) (hw : N^wordExp A B C c u v ≤ w) :
    (batch A B C).size ≤ w ∧ 16+3*R^d ≤ w ∧
      Caps w R d X Y (magnitude A) (magnitude B) (magnitude C) := by
  have hp : ∀ j ≤ wordExp A B C c u v, N^j ≤ w :=
    fun _ hj => (Nat.pow_le_pow_right (by omega) hj).trans hw
  refine ⟨(fixed_le hN _).trans (hp _ (by unfold wordExp; omega)),
    (compact_size hN hn).trans (hp _ (by unfold wordExp; omega)), ?_⟩
  constructor
  · exact (fixed_le hN _).trans (hp _ (by unfold wordExp; omega))
  · exact (fixed_le hN _).trans (hp _ (by unfold wordExp; omega))
  · exact (fixed_le hN _).trans (hp _ (by unfold wordExp; omega))
  · exact (fixed_le hN _).trans (hp _ (by unfold wordExp; omega))
  · apply le_trans _ (hp (u+growthExp c (magnitude A)) (by unfold wordExp resultExp; omega))
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hx (growth_le hR hn _)
  · apply le_trans _ (hp (v+growthExp c (magnitude B)) (by unfold wordExp resultExp; omega))
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hy (growth_le hR hn _)
  · exact (output_le hR hn hx hy).trans (hp _ (by unfold wordExp; omega))

end Word3.Kron
