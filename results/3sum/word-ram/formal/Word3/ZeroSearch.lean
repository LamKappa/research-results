import Word3.ZeroEval

/-!
Whole-cell trace. The two signed channels use one scan. A failed support test recurs on
the remaining tuples. The code never asks for a hidden support list or a polynomial
factorization. Here and in ZeroEval, work denotes the specified local operations.
-/

namespace Word3.Zero

/-- Logical list-operation accounting for tuples.
    At a successor level, charge the range constructor, test and advance,
    the flatMap cases, the map cases with two cons, and the append cases with one cons. -/
def tupleWork (B : ℕ) : ℕ → ℕ
  | 0 => 2
  | k+1 =>
    let b := B+1
    let t := (tuples B k).length
    tupleWork B k + (3*b+1) + b*(1 + (3*t+1) + (2*t+1)) + 1

theorem tupleWork_bound (B K : ℕ) : tupleWork B K ≤ (2 + 13*K) * (B+1)^K := by
  induction K with
  | zero => simp [tupleWork]
  | succ k ih =>
    have hp : 1 ≤ (B+1)^k := Nat.one_le_pow _ _ (by omega)
    have hz : B+1 ≤ (B+1)^(k+1) := by
      rw [Nat.pow_succ']
      simpa using Nat.mul_le_mul_left (B+1) hp
    have hh : tupleWork B k ≤ (2 + 13*k) * (B+1)^(k+1) :=
      ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    have he : tupleWork B (k+1) = tupleWork B k + 6*(B+1) + 2 + 5*(B+1)^(k+1) := by
      simp only [tupleWork, length_tuples, pow_succ]
      ring
    rw [he, show 2+13*(k+1) = (2+13*k)+13 by omega, Nat.add_mul]
    omega

/-- For each attempted tuple, count the outer list case, copying its prefix in
    the append, the scalar test and its branch, in addition to the recurrence. -/
def evalScan (u : ℕ → ℤ) : List (List ℕ) → Measured (Option (List ℕ))
  | [] => ⟨none, 1, 0, 0⟩
  | ts :: rest =>
    let x := evalRoots u (ts ++ ts) 0
    let w := x.work + 2*ts.length + 4
    if x.value == 0 then ⟨some ts, w, x.high, x.last⟩
    else
      let y := evalScan u rest
      ⟨y.value, w + y.work, max x.high y.high, max x.last y.last⟩

theorem evalScan_value (u : ℕ → ℤ) (xs : List (List ℕ)) :
    (evalScan u xs).value = xs.find? (passes u) := by
  induction xs with
  | nil => rfl
  | cons ts rest ih =>
    simp only [evalScan, List.find?_cons, passes, evalRoots_value]
    cases (applyRoots u (ts ++ ts) 0 == 0) <;> simp [ih]

def trialWork (K : ℕ) := 2*K + 6*2^(2*K)

theorem evalScan_bounds {B K P : ℕ} {u : ℕ → ℤ}
    (hp : 1 ≤ P) (hu : ∀ l ≤ 2*K, (u l).natAbs ≤ P)
    {xs : List (List ℕ)} (hs : ∀ ts ∈ xs, ts ∈ tuples B K) :
    (evalScan u xs).work ≤ xs.length * trialWork K + 1 ∧
    (evalScan u xs).high ≤ P * (B+1)^(2*K) ∧ (evalScan u xs).last ≤ 2*K := by
  induction xs with
  | nil => simp [evalScan]
  | cons ts rest ih =>
    obtain ⟨hw, hv, hl⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    obtain ⟨hn, hb⟩ := mem_tuples.mp (hs ts (by simp))
    have hdup : (ts ++ ts).length = 2*K := by simp [hn, Nat.two_mul]
    have hbd : ∀ a ∈ ts ++ ts, a ≤ B := by simpa using hb
    have hh := evalRoots_high (j := 0) (m := u) hp hbd
      (fun l h => hu l (by simpa [hdup] using h))
    have hl' := evalRoots_last u (ts ++ ts) 0
    have hw' := evalRoots_work u (ts ++ ts) 0
    rw [hdup] at hh hl' hw'
    have he : (evalRoots u (ts ++ ts) 0).work + 2*ts.length + 4 = trialWork K := by
      unfold trialWork
      omega
    rw [List.length_cons, Nat.succ_mul]
    simp only [evalScan, he]
    split <;> simp only <;> omega

/-- Eager tuple generation followed by a shared support search and two channel reads. -/
def evalPair (B K : ℕ) (u v w : ℕ → ℤ) : Measured (ℤ × ℤ) :=
  let s := evalScan u (tuples B K)
  let work := tupleWork B K + s.work + 1
  match s.value with
  | none => ⟨(0, 0), work, s.high, s.last⟩
  | some ts =>
    let x := evalChannel ts v
    let y := evalChannel ts w
    ⟨(x.value, y.value), work + x.work + y.work,
      max s.high (max x.high y.high), max s.last (max x.last y.last)⟩

theorem evalPair_value (B K : ℕ) (u v w : ℕ → ℤ) :
    (evalPair B K u v w).value = recoverPair B K u v w := by
  simp only [evalPair, evalScan_value, recoverPair, select]
  cases (tuples B K).find? (passes u) <;> simp only [evalChannel_value]

def scalarFactor (K : ℕ) : ℕ := (2 + 13*K) + trialWork K + 2 + 2*channelWork K

theorem evalPair_bounds {B K P : ℕ} {u v w : ℕ → ℤ}
    (hp : 1 ≤ P) (hu : ∀ l ≤ 2*K, (u l).natAbs ≤ P)
    (hv : ∀ l ≤ K, (v l).natAbs ≤ P) (hw : ∀ l ≤ K, (w l).natAbs ≤ P) :
    (evalPair B K u v w).work ≤ scalarFactor K * (B+1)^K ∧
    (evalPair B K u v w).high ≤ P * (B+1)^(2*K) ∧
    (evalPair B K u v w).last ≤ 2*K := by
  have ht := tupleWork_bound B K
  obtain ⟨hs, hx, hl⟩ := evalScan_bounds hp hu (xs := tuples B K) (fun _ h => h)
  rw [length_tuples, Nat.mul_comm _ (trialWork K)] at hs
  have hpow : 1 ≤ (B+1)^K := Nat.one_le_pow _ _ (by omega)
  have hfix : 2 + 2*channelWork K ≤ (2 + 2*channelWork K) * (B+1)^K := by
    simpa using Nat.mul_le_mul_left (2 + 2*channelWork K) hpow
  have hwork : tupleWork B K + (evalScan u (tuples B K)).work + 1 + 2*channelWork K ≤
      scalarFactor K * (B+1)^K := by
    rw [show scalarFactor K = (2+13*K) + trialWork K + (2 + 2*channelWork K) by
      unfold scalarFactor; omega, Nat.add_mul, Nat.add_mul]
    omega
  have hm := Nat.mul_le_mul_left P
    (Nat.pow_le_pow_right (n := B+1) (by omega) (show K ≤ 2*K by omega))
  simp only [evalPair]
  cases h : (evalScan u (tuples B K)).value with
  | none => simp only; omega
  | some ts =>
    have hs' := h
    rw [evalScan_value] at hs'
    have hts := List.mem_of_find?_eq_some hs'
    obtain ⟨wv, xv, lv⟩ := evalChannel_bounds hts hp hv
    obtain ⟨ww, xw, lw⟩ := evalChannel_bounds hts hp hw
    simp only
    omega

def inputBound (B K R W : ℕ) : ℕ := 1 + R * (W * (B+1)^(2*K))

theorem evalPair_correct {ι : Type*} {B K W : ℕ} {r : Finset ι} {s : ι → ℕ}
    {a b : ι → ℤ} {u v w : ℕ → ℤ}
    (hb : ∀ i ∈ r, s i ≤ B) (hk : (r.image s).card ≤ K)
    (hu : ∀ j ≤ 2*K, u j = moment r s (fun _ => 1) j)
    (hv : ∀ j ≤ K, v j = moment r s a j)
    (hw : ∀ j ≤ K, w j = moment r s b j)
    (hone : 1 ≤ W) (ha : ∀ i ∈ r, (a i).natAbs ≤ W) (hb' : ∀ i ∈ r, (b i).natAbs ≤ W) :
    let q := evalPair B K u v w
    q.value = (atZero r s a, atZero r s b) ∧
    q.work ≤ scalarFactor K * (B+1)^K ∧
    q.high ≤ inputBound B K r.card W * (B+1)^(2*K) ∧ q.last ≤ 2*K := by
  refine ⟨(evalPair_value _ _ _ _ _).trans (recoverPair_correct hb hk hu hv hw), ?_⟩
  apply evalPair_bounds (by unfold inputBound; omega)
  · intro j hj
    have h := moment_prefix_bound hb (w := fun _ => 1) (fun _ _ => hone) hu hj
    exact h.trans (Nat.le_add_left _ _)
  · intro j hj
    have h := moment_prefix_bound hb ha hv hj
    exact h.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega : K ≤ 2*K)))).trans (Nat.le_add_left _ _))
  · intro j hj
    have h := moment_prefix_bound hb hb' hw hj
    exact h.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (by omega : K ≤ 2*K)))).trans (Nat.le_add_left _ _))

end Word3.Zero
