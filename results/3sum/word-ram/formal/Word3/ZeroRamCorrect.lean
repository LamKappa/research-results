import Word3.ZeroRam

/-!
The public decoder API takes only scalars and three bounded moment blocks.
The quantified records below specify their meaning. No support list, rank,
inverse, root candidate or witness is supplied to the physical program.
-/

namespace Word3.Zero.Low

open Word3.Ram

variable {ι α β : Type*} {base B K R W s L : ℕ} {I m : Store} {u v w : ℕ → ℤ}

theorem decode_moments {r : Finset ι} {score : ι → ℕ} {f g : ι → ℤ}
    (hb : ∀ i ∈ r, score i ≤ B) (hk : (r.image score).card ≤ K)
    (hu : ∀ j ≤ 2*K, u j = moment r score (fun _ => 1) j)
    (hv : ∀ j ≤ K, v j = moment r score f j)
    (hw : ∀ j ≤ K, w j = moment r score g j)
    (hone : 1 ≤ W) (hf : ∀ i ∈ r, (f i).natAbs ≤ W) (hg : ∀ i ∈ r, (g i).natAbs ≤ W)
    (hready : Ready base B K m u v w) (hs : required base K ≤ s)
    (hB : B ≤ L) (hL : inputBound B K r.card W * (B+1)^(2*K) ≤ L) :
    ∃ n t, Run I R s L (decode base K) m n t ∧
      t ≤ (B+1)^K * (price base K + 21*K) + 17 ∧
      n (output base K) = atZero r score f ∧ n (output base K+1) = atZero r score g ∧
      ∀ i < output base K, i ≠ base+1 → n i = m i := by
  obtain ⟨ts, hs', _, _⟩ := select_some hb hk hu
  apply decode_run hready hs (by unfold inputBound; omega)
    _ _ _ hB hL (List.mem_of_find?_eq_some hs') (List.find?_some hs')
  · intro xs hl ht
    have hp : passes (moment r score (fun _ => 1)) xs = true := by
      unfold passes at ht ⊢
      rw [← applyRoots_congr (u := u) (v := moment r score (fun _ => 1)) (xs ++ xs) 0
        (fun j hj => hu j (by simpa [hl, Nat.two_mul] using hj))]
      exact ht
    have hc := (passes_iff _ _ _).mp hp
    exact ⟨readChannel_correct hl hc hv, readChannel_correct hl hc hw⟩
  · intro j hj
    exact (moment_prefix_bound hb (w := fun _ => 1) (fun _ _ => hone) hu hj).trans
      (Nat.le_add_left _ _)
  · intro j hj
    exact (moment_prefix_bound hb hf hv hj).trans ((Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (show K ≤ 2*K by omega)))).trans (Nat.le_add_left _ _))
  · intro j hj
    exact (moment_prefix_bound hb hg hw hj).trans ((Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (show K ≤ 2*K by omega)))).trans (Nat.le_add_left _ _))

def decoderCoeff (base c D K : ℕ) := (D^2*c+1)^K * (price base K + 21*K) + 17

theorem decoder_poly {d c D n : ℕ} (hd : d ≤ c*(n.log2+1)) (base K : ℕ) :
    (d*D^2+1)^K * (price base K + 21*K) + 17 ≤
      decoderCoeff base c D K * (n.log2+1)^K := by
  have h₁ := growth_bound (D^2) K (by omega) hd
  rw [Nat.mul_comm (D^2) d] at h₁
  have h₂ := Nat.mul_le_mul_right (price base K + 21*K) h₁
  have h₃ : 17 ≤ 17*(n.log2+1)^K := by
    simpa using Nat.mul_le_mul_left 17 (Nat.one_le_pow K (n.log2+1) (by omega))
  rw [decoderCoeff, Nat.add_mul, Nat.mul_right_comm _ (price base K + 21*K)]
  exact Nat.add_le_add h₂ h₃

/-- The actual RAM decoder on preassembled moment arrays obtained from finite rows.
    The step bound is polylogarithmic for fixed base, c, D and K. The register-window
    bound required base K depends only on static parameters. This statement does not
    charge production of rows or assembly of the arrays themselves. -/
theorem decode_rows {d p D A N c h : ℕ}
    {r : Finset (α × β)} {x : α → Digits d} {y : β → Digits d}
    {z : Digits d} {f a : α → ℤ} {g b : β → ℤ} {us vs ws : Rows}
    (hp : 2*D < p) (hN : 2 ≤ N) (hd : d ≤ c*(N.log2+1)) (hr : r.card ≤ N^2)
    (he : ∀ i ∈ r, ∀ l, (discrepancy x y z i l).natAbs ≤ D)
    (hk : (r.image fun i => residues p (discrepancy x y z i)).card ≤ K)
    (hf : ∀ i ∈ r, (f i.1).natAbs ≤ N^h) (hg : ∀ i ∈ r, (g i.2).natAbs ≤ N^h)
    (ha : ∀ i ∈ r, (a i.1).natAbs ≤ N^h) (hb : ∀ i ∈ r, (b i.2).natAbs ≤ N^h)
    (hu : us = rowsSpec (2*K) (expandedRead r x y (fun _ => 1) (fun _ => 1)))
    (hv : vs = rowsSpec K (expandedRead r x y f g))
    (hw : ws = rowsSpec K (expandedRead r x y a b))
    (hready : Ready base (d*D^2) K m (lookup (table (2*K) z us))
      (lookup (table K z vs)) (lookup (table K z ws)))
    (hs : required base K ≤ s)
    (hL : 2^magnitudeBits N c A D h K ≤ L + 1) :
    ∃ n t, Run I R s L (decode base K) m n t ∧
      t ≤ decoderCoeff base c D K * (N.log2+1)^K ∧
      n (output base K) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer f g i else 0) ∧
      n (output base K+1) =
        (∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then outer a b i else 0) ∧
      ∀ i < output base K, i ≠ base+1 → n i = m i := by
  have hscore : ∀ i ∈ r, score (discrepancy x y z i) ≤ d*D^2 :=
    fun i hi => score_le (he i hi)
  have hunit : ∀ j ≤ 2*K, lookup (table (2*K) z us) j =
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
  have hscl := make_scale (A := A) (D := D) (h := h) hN hd hr le_rfl le_rfl
  have hB : d*D^2 ≤ L := by
    have hx : d*D^2+1 < 2^magnitudeBits N c A D h K :=
      bits_of_scale (e := 1) hN (by omega) (by simpa using hscl.score)
    omega
  have hmax := bits_of_scale hN (show 4+4*K ≤ 4+8*K by omega) (hscl.recovery K)
  obtain ⟨n, t, hrun, hcost, hval, hval', hframe⟩ := decode_moments
    (I := I) (R := R) hscore ((support_le hp he).trans hk) hunit
    (fun _ hj => table_correct hv hj) (fun _ hj => table_correct hw hj)
    (Nat.mul_pos hone hone) hfg hab hready hs hB (by omega)
  have ht (f' : α × β → ℤ) : atZero r (fun i => score (discrepancy x y z i)) f' =
      ∑ i ∈ r, if residues p (discrepancy x y z i) = 0 then f' i else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [score_eq_zero_iff_residues hp (he i hi)]
  exact ⟨n, t, hrun, hcost.trans (decoder_poly hd _ _), hval.trans (ht _),
    hval'.trans (ht _), hframe⟩

end Word3.Zero.Low
