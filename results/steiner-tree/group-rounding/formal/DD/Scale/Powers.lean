import DD.Scale.Layers
namespace DD.Scale
open KSum Physical Finset
noncomputable section

def price (N W k : ℕ) : ℚ := 2^k / 2^(N+W)
def height (N W : ℕ) := 3*N+W+1
def atIndex (W d k : ℕ) := k*W+d

theorem price_eq (N W k : ℕ) : (price N W k:ℝ) = 2^k/2^(N+W) := by
  unfold price;push_cast;rfl

theorem positive (N W k : ℕ) : 0 < (price N W k:ℝ) := by rw [price_eq];positivity

theorem jump (N W k t : ℕ) : (price N W (k+t):ℝ) = 2^t * price N W k := by
  rw [price_eq,price_eq,pow_add];ring
theorem twice (N W k : ℕ) : (price N W (k+1):ℝ) = 2 * price N W k := by
  rw [jump,pow_one]

theorem next (W d k : ℕ) : atIndex W d (k+1) = atIndex W d k + W := by
  simp only [atIndex,add_mul,one_mul];omega

theorem growth (N W d k : ℕ) (w : 0 < W) :
    (price N W (atIndex W d k):ℝ) < price N W (atIndex W d (k+1)) := by
  rw [next,jump]
  exact lt_mul_of_one_lt_left (positive ..) (one_lt_pow₀ (by norm_num) w.ne')

theorem upper (N W d : ℕ) (w : 0 < W) :
    (2:ℝ)^(2*N) ≤ price N W (atIndex W d (height N W)) := by
  rw [price_eq,le_div_iff₀ (by positivity),← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have q := Nat.mul_le_mul_left (height N W) (show 1 ≤ W from w)
  rw [Nat.mul_one] at q
  unfold atIndex
  unfold height at q ⊢
  omega

theorem lower {N W d : ℕ} (w : d < W) :
    (price N W (atIndex W d 0):ℝ) < 1/2^N := by
  rw [price_eq,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  simp [atIndex];omega

theorem rearrange (f : ℕ → ℝ) (W k : ℕ) :
    ∑ d ∈ range W, ∑ j ∈ range k, f (atIndex W d j) =
      ∑ i ∈ range (k*W), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ,sum_add_distrib,ih,Nat.succ_mul]
    rw [sum_range_add];rfl

variable {V E : Type} [DecidableEq V] [DecidableEq E] {c : E → ℝ}
  {w : E → ℚ} {F P : Finset E} {G : Network V E} {T : Finset V}
  {N W d : ℕ}

structure Fits (w : E → ℚ) (es : List E) (N : ℕ) : Prop where
  price_nonneg : ∀ i, 0 ≤ w i
  cheap : ∀ i, 0 < w i → (1:ℝ)/2^N ≤ w i
  billable : bill (fee w) es.toFinset ≤ (2:ℝ)^(2*N)

def floorSet (w : E → ℚ) (es : List E) :=
  (es.filter fun i => decide (w i = 0)).toFinset

variable {es : List E}
omit [DecidableEq V] in
theorem floor0 (w : E → ℚ) (es : List E) : bill (fee w) (floorSet w es) = 0 := by
  apply sum_eq_zero
  intro i hi
  have x : w i = 0 := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  rw [fee,x,Rat.cast_zero]
omit [DecidableEq V] in
theorem bottom (p : Fits w es N) (k : d < W)
    (u : P ⊆ es.toFinset) (l : bill (fee w) P ≤ price N W (atIndex W d 0)) :
    P ⊆ floorSet w es := by
  intro i hi
  refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (u hi),?_⟩)
  apply decide_eq_true
  by_contra h
  have pos := lt_of_le_of_ne (p.price_nonneg i) (Ne.symm h)
  have e : fee w i ≤ bill (fee w) P := single_le_sum (fun j _ => nn p.price_nonneg j) hi
  exact (lower k).not_ge ((p.cheap i pos).trans (e.trans l))

end
end DD.Scale
