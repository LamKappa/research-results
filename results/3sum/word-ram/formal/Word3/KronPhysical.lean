import Word3.KronPack

/-!
Fixed code, signed operands, arbitrary runtime depth including zero. The packed
entrypoints require no precomputed tensor coefficients, powers or strides.
The general entrypoints transform_run and batch_run allow arbitrary disjoint
pointers in a larger ambient memory. No input-line read is used in either call.
-/

namespace Word3.Kron

open Word3.Ram

variable {R d X Y H N c u v w r : ℕ} {M A B C : Mat R} {x y : Vec R d}

theorem le_growth (hR : 0 < R) (hH : 1 ≤ H) (X d : ℕ) :
    X ≤ X * growth R H d := by
  simpa [growth] using Nat.mul_le_mul_left X (Nat.one_le_pow d _ (Nat.mul_pos hR hH))

theorem transform_physical (hN : 2 ≤ N) (hR : 1 < R) (hn : R^d ≤ N^c)
    (M : Mat R) (hx : Bounded x X) (hX : X ≤ N^u) (I : Store) (r : ℕ) :
    let w := N^wordExp M M M c u 0
    let s := singleSpace (R^d)
    let m := packSingle (by omega : 0 < R) x
    (transform 1 M).size ≤ w ∧ s ≤ w ∧ Fits w m ∧
      ∃ n t, Run I r s w (transform 1 M) m n t ∧ Fits w n ∧
        t ≤ transformFactor R * (d+1)*R^d ∧ Placed n 16 (action M x) ∧
        Bounded (action M x) (X * growth R (magnitude M) d) ∧
        PairFrame 4 16 (16+R^d) (R^d) m n := by
  let w := N^wordExp M M M c u 0
  let s := singleSpace (R^d)
  have hR' : 0 < R := by omega
  let m := packSingle hR' x
  obtain ⟨hcode, hmem, hw⟩ := batch_caps (A := M) (B := M) (C := M)
    hN hR hn hX (le_refl (N^0)) (le_refl w)
  have hsw : s ≤ w := by unfold s singleSpace; omega
  have hinput := packSingle_fits hR hR' hsw hx
    ((le_growth hR' (magnitude_bound M).1 X d).trans hw.left)
  have hsize : (transform 1 M).size ≤ w := by
    simp only [batch, Code.size] at hcode
    omega
  have h₁ : Segment s 16 (R^d) := by unfold Segment s singleSpace; omega
  have h₂ : Segment s (16+R^d) (R^d) := by unfold Segment s singleSpace; omega
  have hsep : Separate 16 (16+R^d) (R^d) := .inl le_rfl
  obtain ⟨n, t, hr, ht, hp, hb, _, hf⟩ := transform_run (I := I) (r := r) (m := m)
    hR (by decide : 1 < 4) hsw hw.radix hw.leftCoeff (magnitude_bound M)
    h₁ h₂ hsep (by simp [m, packSingle]) (by simp [m, packSingle]) (by simp [m, packSingle])
    (packSingle_placed hR' x) hx hw.left
  exact ⟨hsize, hsw, hinput, n, t, hr, hr.safe hinput, ht, hp, hb, hf⟩

theorem batch_physical (hN : 2 ≤ N) (hR : 1 < R) (hn : R^d ≤ N^c)
    (A B C : Mat R) (hx : Bounded x X) (hy : Bounded y Y)
    (hX : X ≤ N^u) (hY : Y ≤ N^v) (I : Store) (r : ℕ) :
    let w := N^wordExp A B C c u v
    let s := compact (R^d)
    let m := pack (by omega : 0 < R) x y
    (batch A B C).size ≤ w ∧ s ≤ w ∧ Fits w m ∧
      ∃ n t, Run I r s w (batch A B C) m n t ∧ Fits w n ∧
        t ≤ batchFactor R * (d+1)*R^d ∧ Placed n 16 (contract A B C x y) ∧
        Placed n (16+R^d) (action B y) ∧
        Bounded (contract A B C x y)
          ((X * growth R (magnitude A) d) * (Y * growth R (magnitude B) d) *
            growth R (magnitude C) d) ∧
        Controls n d 16 (16+R^d) (16+2*R^d) ∧
        Preserves m n 16 (16+R^d) (16+2*R^d) (R^d) := by
  let w := N^wordExp A B C c u v
  have hR' : 0 < R := by omega
  obtain ⟨hcode, hs, hw⟩ := batch_caps (A := A) (B := B) (C := C)
    hN hR hn hX hY (le_refl w)
  have hfit := pack_fits hR hR' hs hx hy
    ((le_growth hR' (magnitude_bound A).1 X d).trans hw.left)
    ((le_growth hR' (magnitude_bound B).1 Y d).trans hw.right)
  obtain ⟨n, t, hr, ht⟩ := batch_run (I := I) (r := r)
    hR hs (compact_layout (R^d)) (magnitude_bound A) (magnitude_bound B)
    (magnitude_bound C) hw (pack_controls hR' x y) (pack_left hR' x y)
    (pack_right hR' x y) hx hy
  exact ⟨hcode, hs, hfit, n, t, hr, hr.safe hfit, ht⟩

/-- Any caller-specified constant number e of additional operations per allocated
    word, for example to initialize and reclaim the local buffers, can be charged
    on top of the exact execution time. -/
theorem account_buffers (hR : 0 < R) {t : ℕ} (ht : t ≤ batchFactor R*(d+1)*R^d)
    (e : ℕ) : t + e * compact (R^d) ≤ (batchFactor R+19*e)*(d+1)*R^d := by
  have hn : 1 ≤ R^d := Nat.one_le_pow _ _ hR
  have h₁ : compact (R^d) ≤ 19*((d+1)*R^d) := by
    unfold compact
    rw [Nat.succ_mul d]
    omega
  rw [show (batchFactor R+19*e)*(d+1)*R^d =
    batchFactor R*(d+1)*R^d + e*(19*((d+1)*R^d)) by ring]
  exact Nat.add_le_add ht (Nat.mul_le_mul_left _ h₁)

end Word3.Kron
