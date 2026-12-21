import Word3.Kron

/-!
After t sweeps the low digits are still input digits. The t processed
digits form the high part of the address, in their original relative order.
-/

namespace Word3.Kron

open Word3.Ram

variable {R d t a P i q : ℕ}

theorem block_lt {k B : ℕ} (hi : i < B) (hq : q < k) : i*k+q < B*k := by
  have h := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at h
  omega

theorem split_index {z : ℕ} (hP : 0 < P) (hz : z < R*P) :
    ∃ i : Fin R, ∃ q < P, z = i.val * P + q := by
  refine ⟨⟨z / P, (Nat.div_lt_iff_lt_mul hP).mpr hz⟩, z%P, Nat.mod_lt _ hP, ?_⟩
  exact (Nat.mod_add_div z P).symm.trans (by simp [Nat.mul_comm, Nat.add_comm])

theorem block_inj {i j q u : ℕ} (hq : q < P) (hu : u < P) (he : i*P+q = j*P+u) :
    i = j ∧ q = u := by
  have hi : i ≤ j := by
    by_contra hn
    have := block_lt (show j < i by omega) hu
    omega
  have hj : j ≤ i := by
    by_contra hn
    have := block_lt (show i < j by omega) hq
    omega
  have h := Nat.le_antisymm hi hj
  subst j
  exact ⟨rfl, by omega⟩

theorem offset_snoc (x : Index R d) (k : Fin R) :
    offset (Fin.snoc x k : Index R (d+1)) = offset x + k.val * R^d := by
  rw [offset, Fin.sum_univ_castSucc]
  simp [offset]

theorem offset_lt (x : Index R d) : offset x < R^d := by
  induction d with
  | zero => simp [offset]
  | succ d ih =>
    have ht := ih (Fin.init x)
    rw [← Fin.snoc_init_self x, offset_snoc, Nat.pow_succ', Nat.add_comm]
    exact block_lt (Fin.isLt _) ht

theorem offset_surjective (hR : 0 < R) {z : ℕ} (hz : z < R^d) :
    ∃ x : Index R d, offset x = z := by
  induction d generalizing z with
  | zero =>
    refine ⟨fun k => Fin.elim0 k, ?_⟩
    simp [offset] at hz ⊢
    omega
  | succ d ih =>
    rw [Nat.pow_succ'] at hz
    obtain ⟨i, q, hq, rfl⟩ := split_index (Nat.pow_pos hR) hz
    obtain ⟨x, hx⟩ := ih hq
    exact ⟨Fin.snoc x i, by rw [offset_snoc, hx, Nat.add_comm]⟩

def asFin (x : Index R d) : Fin (R^d) := ⟨offset x, offset_lt x⟩

theorem asFin_bijective (hR : 0 < R) (d : ℕ) :
    Function.Bijective (asFin : Index R d → Fin (R^d)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by simp [Index]⟩
  intro z
  obtain ⟨x, hx⟩ := offset_surjective hR z.isLt
  exact ⟨x, Fin.ext hx⟩

theorem coeff_snoc (M : Mat R) (x y : Index R t) (i j : Fin R) :
    coeff M (Fin.snoc x i : Index R (t+1)) (Fin.snoc y j) = coeff M x y * M i j := by
  rw [coeff, Fin.prod_univ_castSucc]
  simp [coeff]

/-- q is the numerical offset of the remaining low digits. -/
def partialValue (M : Mat R) (x : ℕ → ℤ) (q : ℕ) (y : Index R t) : ℤ :=
  ∑ j : Index R t, coeff M y j * x (offset j + R^t*q)

theorem partialValue_zero (M : Mat R) (x : ℕ → ℤ) (q : ℕ) (y : Index R 0) :
    partialValue M x q y = x q := by
  simp [partialValue, coeff, offset]

theorem partialValue_step (M : Mat R) (x : ℕ → ℤ) (q : ℕ) (y : Index R t) (i : Fin R) :
    partialValue M x q (Fin.snoc y i : Index R (t+1)) =
      ∑ j : Fin R, M i j * partialValue M x (q*R+j.val) y := by
  let e : Fin R × Index R t ≃ Index R (t+1) := Fin.snocEquiv (fun _ => Fin R)
  rw [partialValue, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [partialValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change coeff M _ (Fin.snoc u j : Index R (t+1)) *
    x (offset (Fin.snoc u j : Index R (t+1)) + R^(t+1)*q) = _
  rw [coeff_snoc, offset_snoc, show offset u + j.val*R^t + R^(t+1)*q =
    offset u + R^t*(q*R+j.val) by ring]
  ring

theorem partialValue_full (M : Mat R) (x : ℕ → ℤ) (y : Index R d) :
    partialValue M x 0 y = action M (fun z : Index R d => x (offset z)) y := by
  simp [partialValue, action]

/-- Mixed-radix physical view of the partially transformed vector. -/
def Stage (M : Mat R) (x : ℕ → ℤ) (u t : ℕ) (m : Store) (addr : ℕ) : Prop :=
  ∀ q < R^u, ∀ y : Index R t, m (addr + (offset y * R^u + q)) = partialValue M x q y

theorem stage_start (M : Mat R) (m : Store) (addr d : ℕ) :
    Stage M (fun q => m (addr+q)) d 0 m addr := by
  intro q _ y
  rw [partialValue_zero]
  simp [offset]

theorem stage_end {M : Mat R} {x : ℕ → ℤ} {m : Store} {addr : ℕ}
    (h : Stage M x 0 d m addr) : Placed m addr (action M (fun z : Index R d => x (offset z))) := by
  intro i
  simpa [partialValue_full] using h 0 (by simp) i

/-- A digit swap (q*R+j) ↦ (i*P+q) and the R-term dot product. -/
def Rotated (M : Mat R) (P : ℕ) (m : Store) (src : ℕ) (n : Store) (dst : ℕ) : Prop :=
  ∀ i : Fin R, ∀ q < P, n (dst + (i.val*P+q)) = ∑ j, M i j * m (src+(q*R+j.val))

theorem stage_next {M : Mat R} {x : ℕ → ℤ} {m n : Store} {src dst u : ℕ}
    (hm : Stage M x (u+1) t m src) (hr : Rotated M (R^(u+t)) m src n dst) :
    Stage M x u (t+1) n dst := by
  intro q hq y
  let v := Fin.init y
  let i := y (Fin.last t)
  have he : y = (Fin.snoc v i : Index R (t+1)) := (Fin.snoc_init_self y).symm
  have hsmall : offset v * R^u + q < R^(u+t) := by
    rw [Nat.add_comm u t, Nat.pow_add]
    exact block_lt (offset_lt v) hq
  have had : (offset v + i.val*R^t)*R^u + q =
      i.val * R^(u+t) + (offset v*R^u+q) := by rw [pow_add]; ring
  rw [he, offset_snoc, had, hr i _ hsmall, partialValue_step]
  apply Finset.sum_congr rfl
  intro j _
  have hij : q*R+j.val < R^(u+1) := by rw [Nat.pow_succ]; exact block_lt hq j.isLt
  rw [show (offset v*R^u+q)*R+j.val = offset v * R^(u+1)+(q*R+j.val) by ring, hm _ hij]

theorem entry_product (A B C : Mat R) (k i j : Index R d) :
    (∏ l, entry A B C (k l) (i l) (j l)) =
      ∑ t : Index R d, coeff C k t * coeff A t i * coeff B t j := by
  simp only [entry]
  rw [Fintype.prod_sum]
  simp only [coeff, Finset.prod_mul_distrib]

theorem tensor_eq_contract (A B C : Mat R) (x y : Vec R d) :
    tensor A B C x y = contract A B C x y := by
  funext k
  unfold tensor action contract
  simp only [Finset.sum_mul, Finset.mul_sum, entry_product]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring

end Word3.Kron
