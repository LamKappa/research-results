import DD.Time.History
import DD.Time.Rational
import DD.LLP.Minimize
/-! Prefix and size facts for the exact rational weak minimizer. -/
namespace DD.Time
open KSum KSum.BT KSum.BT.BitSizes LLP
variable {I : Type} (J : Finset I) (R : List ((I → ℚ) × ℚ))
  (c : I → ℚ) (ε δ : ℚ)

def update (x : I → ℚ) :=
  match R.find? (LLP.test J ε x) with
  | none => push δ (fun i => -(c i)) x
  | some row => push δ row.1 x
def keepRow (x : I → ℚ) :=
  match R.find? (LLP.test J ε x) with
  | none => some x
  | some _ => none

theorem same_trials (n : ℕ) (x : I → ℚ) :
    trials J R c ε δ n x =
      history (update J R c ε δ) (keepRow J R ε) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n h =>
    rw [start,trials,update,keepRow]
    cases m : R.find? (LLP.test J ε x) with
    | none =>
      change x :: trials J R c ε δ n (push δ (fun i => -(c i)) x) =
        x :: history (update J R c ε δ) (keepRow J R ε) n _
      rw [h]
    | some r =>
      change trials J R c ε δ n (push δ r.1 x) =
        history (update J R c ε δ) (keepRow J R ε) n _
      rw [h]

variable [Fintype I] [Enc I]
def rate (c : I → ℚ) (R : List ((I → ℚ) × ℚ)) (δ : ℚ) :=
  size δ + size c + size R + 4

theorem point (n : ℕ) (j : I) :
    mass (advance (update J R c ε δ) (fun _ => 0) n j) ≤
      4 + n*rate c R δ := by
  induction n with
  | zero => simp [advance]
  | succ n h =>
    let y := advance (update J R c ε δ) (fun _ => 0) n
    have bound (d : I → ℚ) (q : mass (d j) ≤ size c + size R) :
        mass (push δ d y j) ≤ 4+(n+1)*rate c R δ := by
      rw [push,rate,Nat.succ_mul]
      rw [rate] at h
      have z := increment (y j) (d j) δ
      dsimp only [y] at z ⊢
      omega
    change mass (update J R c ε δ y j) ≤ _
    rw [update]
    cases hs : R.find? (LLP.test J ε y) with
    | none =>
      apply bound
      rw [mass_neg]
      exact (lookupSize c j).trans (Nat.le_add_right ..)
    | some r =>
      exact bound _ ((rowSize (List.mem_of_find?_eq_some hs) j).trans (Nat.le_add_left ..))

omit [Fintype I] [Enc I] in
theorem among (l : List (I → ℚ)) (x : I → ℚ) :
    l.foldl (keep J c) x ∈ x::l := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (keep J c x a)) with m|m
    · simp only [List.mem_cons,m]
      rw [keep];split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)

end DD.Time
