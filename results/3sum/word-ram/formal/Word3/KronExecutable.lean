import Word3.KronAudited
import Word3.KronExecute

/-!
Bridge between the physical call and a finite array replay. complete supplies
the exact recorded clock; sound proves that any successful replay is an actual
run. The interpreter and its fuel do not enter the compiled code tree.
-/

namespace Word3.Kron.Replay

open Word3.Ram

variable {R d a b c w r s X Y : ℕ} {x y : Vec R d} {I m : Store} {A B C : Mat R}

def image (m : Store) (s : ℕ) : Memory := Array.ofFn (fun i : Fin s => m i.val)

theorem image_size (m : Store) (s : ℕ) : (image m s).size = s := by simp [image]

theorem image_agrees (m : Store) {i : ℕ} (hi : i < s) : read (image m s) i = m i := by
  rw [read, Array.getElem?_eq_getElem (by rw [image_size]; exact hi)]
  simp [image]

theorem image_exact (h : ∀ i ≥ s, m i = 0) : read (image m s) = m := by
  funext i
  by_cases hi : i < s
  · exact image_agrees m hi
  · rw [read, Array.getElem?_eq_none (by rw [image_size]; omega), h _ (by omega)]
    rfl

theorem pack_exact (hR : 0 < R) (x y : Vec R d) :
    read (image (pack hR x y) (compact (R^d))) = pack hR x y := by
  apply image_exact
  intro i hi
  unfold compact at hi
  unfold pack
  split_ifs <;> first | rfl | omega

theorem batch_executable {HA HB HC : ℕ} (hR : 1 < R) (hsw : s ≤ w) (hl : Layout s a b c (R^d))
    (hA : CoeffBound A HA) (hB : CoeffBound B HB) (hC : CoeffBound C HC)
    (hw : Caps w R d X Y HA HB HC)
    (hctl : Controls m d a b c) (hx : Placed m a x) (hy : Placed m b y)
    (hX : Bounded x X) (hY : Bounded y Y)
    (hout : ∀ i ≥ s, m i = 0) :
    ∃ n, execute I r s w (batchClock R d) (batch A B C) (image m s) =
        some (n, batchClock R d) ∧ n.size = s ∧
      Run I r s w (batch A B C) m (read n) (batchClock R d) ∧
      batchClock R d ≤ batchFactor R*(d+1)*R^d ∧
      BatchEvidence I r s w a b d HA HB HC X Y A B C m (read n) ∧
      Placed (read n) a (contract A B C x y) ∧ Preserves m (read n) a b c (R^d) := by
  obtain ⟨z, hr, ht, he, hz, _, _, _, hf⟩ :=
    batch_audited (I := I) (r := r) hR hsw hl hA hB hC hw hctl hx hy hX hY
  obtain ⟨n, hresult, hn, hv⟩ :=
    complete hr (image_size _ _) (image_exact hout) le_rfl
  rw [← hv] at hr he hz hf
  exact ⟨n, hresult, hn, hr, ht, he, hz, hf⟩

theorem packed_batch_executable {N c u v : ℕ}
    (hN : 2 ≤ N) (hR : 1 < R) (hn : R^d ≤ N^c)
    (A B C : Mat R) (hx : Bounded x X) (hy : Bounded y Y)
    (hX : X ≤ N^u) (hY : Y ≤ N^v) (I : Store) (r : ℕ) :
    let w := N^wordExp A B C c u v
    let s := compact (R^d)
    let m := pack (by omega : 0 < R) x y
    (batch A B C).size ≤ w ∧ s ≤ w ∧ Fits w m ∧
      ∃ n, execute I r s w (batchClock R d) (batch A B C) (image m s) =
        some (n, batchClock R d) ∧ n.size = s ∧
        Run I r s w (batch A B C) m (read n) (batchClock R d) ∧ Fits w (read n) ∧
        batchClock R d ≤ batchFactor R*(d+1)*R^d ∧
        BatchEvidence I r s w 16 (16+R^d) d (magnitude A) (magnitude B) (magnitude C)
          X Y A B C m (read n) ∧
        Placed (read n) 16 (contract A B C x y) ∧
        Bounded (contract A B C x y)
          ((X*growth R (magnitude A) d)*(Y*growth R (magnitude B) d)*
            growth R (magnitude C) d) ∧
        Preserves m (read n) 16 (16+R^d) (16+2*R^d) (R^d) := by
  let w := N^wordExp A B C c u v
  have hR' : 0 < R := by omega
  obtain ⟨hcode, hs, hw⟩ := batch_caps (A := A) (B := B) (C := C)
    hN hR hn hX hY (le_refl w)
  have hfit := pack_fits hR hR' hs hx hy
    ((le_growth hR' (magnitude_bound A).1 X d).trans hw.left)
    ((le_growth hR' (magnitude_bound B).1 Y d).trans hw.right)
  obtain ⟨z, hr, ht, he, hz, _, hbound, _, hf⟩ :=
    batch_audited (I := I) (r := r) hR hs (compact_layout (R^d)) (magnitude_bound A)
      (magnitude_bound B) (magnitude_bound C) hw (pack_controls hR' x y)
      (pack_left hR' x y) (pack_right hR' x y) hx hy
  obtain ⟨n, hresult, hn', hv⟩ :=
    complete hr (image_size _ _) (pack_exact hR' x y) le_rfl
  rw [← hv] at hr he hz hf
  exact ⟨hcode, hs, hfit, n, hresult, hn', hr, hr.safe hfit, ht, he, hz, hbound, hf⟩

end Word3.Kron.Replay
