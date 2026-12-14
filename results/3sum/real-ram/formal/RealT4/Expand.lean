import RealT4.Product

noncomputable section
namespace RealT4.AP

/-- Specifications for the three successive sparse aggregates. -/
def cols (D K k : ℕ) (δ : ℝ) (Q : List Query) (j : ℕ) : ℝ :=
  total Q (fun q => if q.2.1=j then δ * 2^(k*finish D K q) else 0)
def keys (Y : List Right) (W : ℕ → ℝ) (s : ℕ) : ℝ :=
  total Y (fun y => if y.1=s then (y.2.2:ℝ)*W y.2.1 else 0)
def evalZ (D K k : ℕ) (X : List Left) (V : ℕ → ℝ) : ℝ :=
  total X (fun x => 2^(k*start D K x) * ((x.2.2.2:ℝ)*V x.2.1))

variable {A D K : ℕ} {X : List Left} {Q : List Query}

theorem Valid.expanded (H : Valid A D K X Q) (k : ℕ) (δ : ℝ) (Y : List Right) :
    evalZ D K k X (keys Y (cols D K k δ Q)) =
      δ * Lane.atScale k (2*A*D*K) (coeff D K X Y Q) := by
  unfold evalZ coeff
  rw [Lane.map_total, ← total_mul]
  apply total_congr
  intro x hx
  unfold keys
  rw [Lane.map_total, ← total_mul, ← total_mul, ← total_mul]
  apply total_congr
  intro y _
  rw [Lane.map_total, ← total_mul]
  by_cases hh : y.1 = x.2.1
  · rw [ite_eq_left hh]
    unfold cols
    rw [← total_mul, ← total_mul, ← total_mul]
    apply total_congr
    intro q hq
    rw [Lane.atomic,ite_eq_left (H.cross_lt hx hq)]
    by_cases he : q.2.1=y.2.1
    · simp only [wt,hh,he,and_self,ite_true,Int.cast_mul]
      rw [cross, Nat.mul_add, pow_add]
      ring
    · simp [wt,he,Ne.symm he]
  · rw [ite_eq_right hh, mul_zero, mul_zero, eq_comm]
    apply total_zero
    intro q hq
    simp [Lane.atomic, H.cross_lt hx hq,wt,Ne.symm hh]

/-- Use the real program decoder on the additive aggregate. -/
theorem Valid.read_program (H : Valid A D K X Q) (Y : List Right)
    {M b W : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hl : ∀ x ∈ X, x.2.2.2.natAbs ≤ W) (hr : ∀ y ∈ Y, y.2.2.natAbs ≤ W)
    (hbound : limit X Y Q W < 2^b)
    (hL : 2*A*D*K ≤ M) (hb : b+1 ≤ M) (hc : 2^(b+1) ≤ M) :
    Machine.Runs M Machine.decodeP
      ((b,2*A*D*K,δ),evalZ D K (b+1) X (keys Y (cols D K (b+1) δ Q)))
      ((List.range (2*A*D*K)).map (coeff D K X Y Q))
      (200*(2*A*D*K+1)*(b+2)) := by
  rw [H.expanded]
  exact Lane.unpack hd _ (fun i _ => lt_of_le_of_lt (coeff_bound _ _ _ i Q hl hr) hbound) hL hb hc

theorem Valid.fetched (H : Valid A D K X Q) (Y : List Right)
    {q : Query} (hq : q ∈ Q) {u : ℕ} (hu : u<K) :
    ((List.range (2*A*D*K)).map (coeff D K X Y Q))[whereAt D K q u]? =
        some (answer X Y q u) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using H.out_lt hq hu)]
  simp [H.product Y hq hu]

end RealT4.AP
