import RealT4.Main

/-!
Only cylinder events are needed. A law assigns probabilities to finite initial
histories of an infinite stream. For a cost determined by a finite prefix we
prove that its expectation is independent of the chosen representatives and
of any further refinement. The fair source is specified one *next bit* at a
time, before choosing the input or the length of the run.
-/
noncomputable section
namespace RealT4.Fair
open RealT4.Probability RealT4.Fresh RealT4.Flip

structure Law where
  mass : List Bool → ℝ
  empty : mass [] = 1
  nonneg : ∀ z, 0 ≤ mass z
  split : ∀ z, mass (z ++ [false]) + mass (z ++ [true]) = mass z

/-- Independence from the whole history and fairness, in multiplication form
so that no conditional probability at a null history needs to be defined. -/
def Law.Independent (μ : Law) : Prop :=
  ∀ (z : List Bool) (b : Bool), μ.mass (z ++ [b]) = μ.mass z * (1 / 2)

def coins : Law where
  mass z := (1 / 2 : ℝ)^z.length
  empty := by simp
  nonneg _ := by positivity
  split z := by simp only [List.length_append, List.length_singleton, pow_succ]; ring

theorem coins_independent : coins.Independent := by
  intro z b
  simp only [coins, List.length_append, List.length_singleton, pow_succ]

theorem history (μ : Law) (h : μ.Independent) (z : List Bool) :
    μ.mass z = 1 / (2 : ℝ)^z.length := by
  induction z using List.reverseRecOn with
  | nil => simp [μ.empty]
  | append_singleton z b ih =>
    rw [h, ih, List.length_append, List.length_singleton, pow_succ, div_mul_div_comm, one_mul]

theorem uniform (μ : Law) (h : μ.Independent) (n : ℕ) (z : List Bool)
    (hz : z ∈ space n) : μ.mass z = 1 / (2 : ℝ)^draws n := by
  rw [history μ h, (space_ok n).2.2.2 z |>.mp hz]

private theorem by_head (k : ℕ) (f : List Bool → ℝ) :
    total (bitsOf (k+1)) f = total (bitsOf k) (fun z => f (false::z)) +
      total (bitsOf k) (fun z => f (true::z)) := by
  simp [total, bitsOf, packets, List.product_cons, Function.comp_def]

/-- Regroup the enumeration by the last bit, preserving the first k bits. -/
private theorem by_last (k : ℕ) (f : List Bool → ℝ) :
    total (bitsOf (k+1)) f =
      total (bitsOf k) (fun z => f (z ++ [false]) + f (z ++ [true])) := by
  induction k generalizing f with
  | zero => simp [total, bitsOf, packets, List.product_cons]
  | succ k ih =>
    rw [by_head, ih, ih, by_head k]
    rfl

theorem normalized (μ : Law) (k : ℕ) : total (bitsOf k) μ.mass = 1 := by
  induction k with
  | zero => simp [bitsOf, packets, μ.empty]
  | succ k ih => simp only [by_last, μ.split, ih]

def Depends (k : ℕ) (F : Stream → ℕ) : Prop :=
  ∀ u v : Stream, (∀ i < k, u i = v i) → F u = F v

def mean (μ : Law) (k : ℕ) (F : Stream → ℕ) : ℝ :=
  total (bitsOf k) (fun z => μ.mass z * F (replay z))

theorem representatives (μ : Law) {k : ℕ} {F : Stream → ℕ} (h : Depends k F)
    (r : List Bool → Stream) (hr : ∀ z ∈ bitsOf k, (List.range k).map (r z) = z) :
    mean μ k F = total (bitsOf k) (fun z => μ.mass z * F (r z)) := by
  refine total_congr _ (fun z hz => congrArg (fun t : ℕ => μ.mass z * t) (h _ _ ?_))
  intro i hi
  have e := congrArg (fun s : List Bool => s[i]?) (hr z hz)
  simp [hi] at e
  simp [replay, ← e]

private theorem Depends.extend {k : ℕ} {F : Stream → ℕ} (h : Depends k F)
    {z : List Bool} (hz : k ≤ z.length) (b : Bool) :
    F (replay (z ++ [b])) = F (replay z) := by
  apply h
  intro i hi
  simp only [replay, List.getElem?_append_left (hi.trans_le hz)]

theorem mean_consistent (μ : Law) {k l : ℕ} {F : Stream → ℕ}
    (h : Depends k F) (hkl : k ≤ l) : mean μ l F = mean μ k F := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [← ih, mean, mean, by_last]
    apply total_congr
    intro z hz
    have e := h.extend (hl.trans_eq (bits_mem.mp hz).symm)
    rw [e, e, ← add_mul, μ.split]

/-- In particular every event determined by earlier bits is independent of
the next bit. More generally F can be any natural-valued weight on the past. -/
theorem independent_next (μ : Law) (hi : μ.Independent) {k : ℕ} {F : Stream → ℕ}
    (h : Depends k F) (b : Bool) :
    mean μ (k+1) (fun w => if w k = b then F w else 0) = (1/2) * mean μ k F := by
  rw [mean, mean, by_last, ← total_mul]
  apply total_congr
  intro z hz
  have e := h.extend (bits_mem.mp hz).symm.le
  have last (a : Bool) : replay (z ++ [a]) k = a := by
    rw [← bits_mem.mp hz]
    simp [replay]
  rw [last, last, e, e, hi, hi]
  cases b <;> simp <;> ring

theorem mean_mono (μ : Law) (k : ℕ) {F G : Stream → ℕ} (h : ∀ w, F w ≤ G w) :
    mean μ k F ≤ mean μ k G :=
  List.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h _)) (μ.nonneg z))

/-- The expectation of the prefix indicator gives the law of the actual supply. -/
theorem supply_probability (μ : Law) (n : ℕ) (z : List Bool) (hz : z ∈ space n) :
    mean μ (draws n) (fun w => if supply n w = z then 1 else 0) = μ.mass z := by
  unfold mean
  rw [← space, total_unique (space_ok n).1 hz]
  · simp [supply_replay hz]
  · intro y hy hne
    simp [supply_replay hy, hne]

private theorem cast_total (xs : List (List Bool)) (f : List Bool → ℕ) :
    total xs (fun z => (f z : ℝ)) = ((total xs f : ℕ) : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons, total_cons, ih, Nat.cast_add]

theorem mean_eq (μ : Law) (h : μ.Independent) (k : ℕ) (F : Stream → ℕ) :
    mean μ k F = ((total (bitsOf k) (fun z => F (replay z)) : ℕ) : ℝ) / 2^k := by
  rw [← cast_total, ← mul_one_div, mul_comm, ← total_mul]
  apply total_congr
  intro z hz
  rw [history μ h, bits_mem.mp hz]

private theorem square {T d n b : ℕ}
    (ht : T^2 ≤ (2^d)^2 * (n+1)^3 * slack n^b) :
    ((T : ℝ) / 2^d)^2 ≤ ((n : ℝ)+1)^3 * (slack n : ℝ)^b := by
  have e : (T : ℝ)^2 ≤ ((2:ℝ)^d)^2 * ((n:ℝ)+1)^3 * (slack n:ℝ)^b := by
    exact_mod_cast ht
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm _ (((2 : ℝ)^d)^2), ← mul_assoc]
  exact e

open RealT4.Machine RealT4.EndToEnd

/-- Apply the squared finite sum to one fixed input. The factor c can cover
a constant number of elementary RAM operations for each tick. -/
theorem expected (μ : Law) (h : μ.Independent) (c : ℕ) {X : Type} [Fmt X]
    (p : RandomProgram X) (n : ℕ) (x : X) {b : ℕ}
    (ht : (total (space n) (fun z => (drive p n x (replay z)).cost))^2 ≤
      (2^draws n)^2 * (n+1)^3 * slack n^b) :
    ∃ t : ℝ, 0 ≤ t ∧ t^2 ≤ ((n:ℝ)+1)^3 * (slack n:ℝ)^b ∧
      mean μ (draws n) (fun w => c * (drive p n x w).cost) = c*t := by
  refine ⟨((total (space n) (fun z => (drive p n x (replay z)).cost) : ℕ) : ℝ) / 2^draws n,
    by positivity, square ht, ?_⟩
  rw [mean_eq μ h, total_scale, Nat.cast_mul, mul_div_assoc]
  rfl

/-- Transfer to any clock on this same run that is determined by the
consumed prefix and dominated pointwise, even when observed on a finer grid. -/
theorem expected_le (μ : Law) (h : μ.Independent) (c : ℕ) {X : Type} [Fmt X]
    (p : RandomProgram X) (n : ℕ) (x : X) {b : ℕ}
    (ht : (total (space n) (fun z => (drive p n x (replay z)).cost))^2 ≤
      (2^draws n)^2 * (n+1)^3 * slack n^b)
    {F : Stream → ℕ} (hF : Depends (draws n) F)
    (hc : ∀ w, F w ≤ c * (drive p n x w).cost) :
    ∃ t : ℝ, 0 ≤ t ∧ t^2 ≤ ((n:ℝ)+1)^3 * (slack n:ℝ)^b ∧
      ∀ k ≥ draws n, mean μ k F ≤ c*t := by
  obtain ⟨t, h₀, h₂, he⟩ := expected μ h c p n x ht
  refine ⟨t, h₀, h₂, ?_⟩
  intro k hk
  rw [mean_consistent μ hF hk, ← he]
  exact mean_mono μ _ hc

end RealT4.Fair
