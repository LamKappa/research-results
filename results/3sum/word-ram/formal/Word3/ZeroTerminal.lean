import Word3.ZeroWork

/-!
Joint specialization to one cell. Rows are finite arrays supplied to the procedure,
in the proved term order. The equations describing these arrays are obligations of the
upstream convolution and correction routine. No cap on the number of distinct scores
is required in addition to the residue-vector cap.
-/

namespace Word3.Zero

variable {α β : Type*} {d p D K N c A h F G j : ℕ}

/-- A single common bound over every partial product and partial signed sum, for any
    subset of each accumulation. This excludes the upstream implementation's own
    temporaries. -/
def RowSafe (M : ℕ) (r : Finset (α × β)) (x : α → Digits d) (y : β → Digits d)
    (z : Digits d) (f : α → ℤ) (g : β → ℤ) (j : ℕ) : Prop :=
  (∀ t : Term d j, ∀ i ∈ r,
    (assign xTerm (x i.1) (f i.1) t).natAbs < M ∧
    (assign yTerm (y i.2) (g i.2) t).natAbs < M ∧
    ∀ S : Finset (Fin j),
      (∏ k ∈ S, xTerm (x i.1 (t k).1) (t k).2).natAbs < M ∧
      (∏ k ∈ S, yTerm (y i.2 (t k).1) (t k).2).natAbs < M) ∧
  (∀ t : Term d j, ∀ S : Finset (Fin j),
    (∏ k ∈ S, zTerm (z (t k).1) (t k).2).natAbs < M) ∧
  (∀ t : Term d j, ∀ s ⊆ r, (expandedRead s x y f g j t).natAbs < M) ∧
  (∀ T : Finset (Term d j),
    (∑ t ∈ T, expandedRead r x y f g j t * factor zTerm z t).natAbs < M)

theorem rowSafe {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f : α → ℤ} {g : β → ℤ}
    (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hz : ∀ l, (z l).natAbs ≤ A)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (hj : j ≤ 2*K) :
    RowSafe (2^magnitudeBits N c A D h K) r x y z f g j := by
  obtain ⟨hs, hfx, hgy, ht, hv, _⟩ := read_width (A := A) (D := D) (h := h)
    hN hd hr le_rfl le_rfl hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t i hi
    simp only [assign, evalFactor_eq]
    exact ⟨lt_of_le_of_lt (source_bound (xTerm_bound _) (hx i hi) (hf i hi) t) hfx,
      lt_of_le_of_lt (source_bound (yTerm_bound _) (hy i hi) (hg i hi) t) hgy, fun S =>
      ⟨lt_of_le_of_lt (partial_factor_bound (xTerm_bound _) (hx i hi) t S) hs,
       lt_of_le_of_lt (partial_factor_bound (yTerm_bound _) (hy i hi) t S) hs⟩⟩
  · exact fun t S => lt_of_le_of_lt (partial_factor_bound (zTerm_bound _) hz t S) hs
  · exact fun t _ h => lt_of_le_of_lt (partial_read_bound hx hy hf hg h t) ht
  · exact fun T => lt_of_le_of_lt (partial_assembly_bound (a := expandedRead r x y f g)
      hx hy hz hf hg (fun _ => rfl) T) hv

/-- Joint correctness, local work, input lengths, maximum moment index, and width
    guarantee. Here N is n+2 and h bounds each *grouped* source weight exponent.
    q.work counts the decoder only. localWork additionally charges row processing.
    The first weight channel may be used for multiplicities. -/
theorem terminal_correct {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f a : α → ℤ} {g b : β → ℤ} {u v w : Rows}
    (hp : 2*D < p) (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (hx : ∀ i ∈ r, ∀ l, (x i.1 l).natAbs ≤ A)
    (hy : ∀ i ∈ r, ∀ l, (y i.2 l).natAbs ≤ A)
    (hz : ∀ l, (z l).natAbs ≤ A)
    (he : ∀ i ∈ r, ∀ l, (discrepancy x y z i l).natAbs ≤ D)
    (hk : (r.image fun i => residues p (discrepancy x y z i)).card ≤ K)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (ha : ∀ i ∈ r, (a i.1).natAbs ≤ N^h) (hb : ∀ i ∈ r, (b i.2).natAbs ≤ N^h)
    (hu : u = rowsSpec (2*K) (expandedRead r x y (fun _ => 1) (fun _ => 1)))
    (hv : v = rowsSpec K (expandedRead r x y f g))
    (hw : w = rowsSpec K (expandedRead r x y a b)) :
    let L := N.log2+1
    let M := 2^magnitudeBits N c A D h K
    let q := evalRows D K z u v w
    q.value =
      (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer f g i else 0,
       ∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer a b i else 0) ∧
    q.last ≤ 2*K ∧ q.high < M ∧
    localWork d K q ≤ localCoeff c D K * L^(2*K) ∧
    rowsSize u + rowsSize v + rowsSize w ≤ queryCoeff c K * L^(2*K) ∧
    sourceWork d K ≤ ((factorWork (2*K)+1)*queryCoeff c K) * L^(2*K) ∧
    (∀ j ≤ 2*K, RowSafe M r x y z (fun _ => 1) (fun _ => 1) j) ∧
    (∀ j ≤ K, RowSafe M r x y z f g j ∧ RowSafe M r x y z a b j) := by
  have hscore : ∀ i ∈ r, score (discrepancy x y z i) ≤ d*D^2 :=
    fun i hi => score_le (he i hi)
  have hunit : ∀ j ≤ 2*K, lookup (table (2*K) z u) j =
      moment r (fun i => score (discrepancy x y z i)) (fun _ => 1) j := by
    intro j hj
    simpa [outer, moment] using table_correct (z := z) hu hj
  have hone : 1 ≤ N^h := Nat.one_le_pow _ _ (by omega)
  have hfg : ∀ i ∈ r, (outer f g i).natAbs ≤ N^h * N^h := by
    intro i hi
    rw [outer, Int.natAbs_mul]
    exact Nat.mul_le_mul (hf i hi) (hg i hi)
  have hab : ∀ i ∈ r, (outer a b i).natAbs ≤ N^h * N^h := by
    intro i hi
    rw [outer, Int.natAbs_mul]
    exact Nat.mul_le_mul (ha i hi) (hb i hi)
  obtain ⟨_, hwork, hwidth, hlast⟩ := evalPair_correct hscore ((support_le hp he).trans hk)
    hunit (fun _ hj => table_correct hv hj) (fun _ hj => table_correct hw hj)
    (Nat.mul_pos hone hone) hfg hab
  obtain ⟨_, _, _, _, _, hmax⟩ := read_width (A := A) (D := D) (h := h) (K := K) hN hd hr
    le_rfl le_rfl (le_refl _)
  refine ⟨evalRows_value hp he hk hu hv hw, hlast, lt_of_le_of_lt hwidth hmax,
    localWork_poly (by omega) hd hwork, ?_, sourceWork_poly (by omega) hd K, ?_, ?_⟩
  · rw [hu, hv, hw, rowsSize_eq, rowsSize_eq, rowsSize_eq]
    exact queries_poly (by omega) hd K
  · exact fun _ hj => rowSafe hN hd hr hx hy hz (fun _ _ => hone) (fun _ _ => hone) hj
  · intro j hj
    exact ⟨rowSafe hN hd hr hx hy hz hf hg (by omega), rowSafe hN hd hr hx hy hz ha hb (by omega)⟩

end Word3.Zero
