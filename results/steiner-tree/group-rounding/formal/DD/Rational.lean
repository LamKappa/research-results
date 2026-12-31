import DD.Purchase
/-! The actual deterministic ordering can be taken over rationals.
No quantity depending on a sampled clock appears in the computation. -/
namespace DD.Clock
open KSum Finset
variable {V I : Type} [DecidableEq V] (J : Finset I) (G : I → Finset V)
    (x : I → ℚ) (q : I → Finset V → ℚ) (B : Finset V)

theorem cast_mu : ((mu J G x B : ℚ) : ℝ) = mu J G (fun i => (x i : ℝ)) B := by
  unfold mu
  rw [Rat.cast_sum]
  exact sum_congr rfl (fun _ _ => by split <;> simp)

theorem cast_sigma : ((sigma J G x B : ℚ) : ℝ) = sigma J G (fun i => (x i : ℝ)) B := by
  unfold sigma
  rw [Rat.cast_sum]
  exact sum_congr rfl (fun _ _ => by split <;> simp)

theorem cast_coeff (f : Finset V → ℚ) : ((coeff f B : ℚ) : ℝ) =
    coeff (fun A => (f A : ℝ)) B := by
  simp only [coeff,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]

theorem cast_value (f : Finset V → ℚ) : ((value J G x f B : ℚ) : ℝ) =
    value J G (fun i => (x i : ℝ)) (fun A => (f A : ℝ)) B := by
  simp only [value,Rat.cast_sum,Rat.cast_div,cast_coeff,cast_mu]

theorem cast_potential : ((potential J G x q B : ℚ) : ℝ) =
    potential J G (fun i => (x i : ℝ)) (fun i A => (q i A : ℝ)) B := by
  simp only [potential,Rat.cast_sum,Rat.cast_mul,cast_value]

theorem cast_valid {k : ℕ} (h : Valid J G x B k) :
    Valid J G (fun i => (x i : ℝ)) B k := by
  refine ⟨⟨?_,?_⟩,h.inU,h.rank,?_⟩
  · intro i hi
    exact_mod_cast h.nonneg i hi
  · intro u hu
    rw [← cast_mu,h.full u hu,Rat.cast_one]
  · intro A s t n
    rw [← cast_mu, ← cast_sigma]
    exact_mod_cast h.rows A s t n

variable [DecidableEq I] (order : List I)
theorem cast_qualifies :
    qualifies order G (fun i => (x i : ℝ)) (fun i A => (q i A : ℝ)) B =
      qualifies order G x q B := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [qualifies,decide_eq_true_eq,← cast_potential,← Rat.cast_add,
    Rat.cast_le,Rat.cast_pos]

theorem cast_run (n : ℕ) :
    run order G (fun i => (x i : ℝ)) (fun i A => (q i A : ℝ)) n B =
      run order G x q n B := by
  induction n generalizing B with
  | zero => rfl
  | succ n ih =>
    rw [run,run,cast_qualifies]
    cases order.find? (qualifies order G x q B) <;> simp only [ih]
end DD.Clock
