import Word3.StreamMove

/-! Exhaustive compact-index scan. Injectivity ensures that no later write
    invalidates an output already generated. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a R d src dst p q k len : ℕ}
    {e : Fin a ↪ Fin R} {dir : Direction}

theorem Readable.move (h : Readable dir e d w src dst p q m)
    (hf : ∀ i, Visible i → n i = m i) (h1 : Visible src) (h2 : Visible dst)
    (hg : ∀ x : Index a d, n (p+fromIx dir e x) = m (p+fromIx dir e x)) :
    Readable dir e d w src dst p q n :=
  ⟨(hf _ h1).trans h.fromSlot, (hf _ h2).trans h.toSlot,
    (hf _ ⟨.inl (by decide), by decide⟩).trans h.depth,
    (hf _ ⟨.inr (by decide), by decide⟩).trans h.one,
    fun x => by rw [hg]; exact h.data x⟩

theorem transfer_loop (h : Move dir e d s w src dst p q)
    (hm : Readable dir e d w src dst p q m) (hk : k ≤ a^d) (hc : m 4 = (k : ℤ)) :
    ∃ n, Run I l s w (.loop 4 (item dir e src dst)) m n (k*(198+d*digitCost a)+3) ∧
      (∀ x : Index a d, offset x < k → n (q+toIx dir e x) = m (p+fromIx dir e x)) ∧
      (∀ i, i < 4 ∨ 16 ≤ i →
        (∀ x : Index a d, offset x < k → i ≠ q+toIx dir e x) → n i = m i) := by
  have hs := h.fromBuf.visible
  have hlo := h.toBuf.1
  induction k generalizing m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨m, .stop (by omega) hc, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := reach (show k < a^d from hk)
    obtain ⟨y, h₁, hy, hout, hf⟩ := item_run (I := I) (l := l) h hm x (by rwa [hx])
    have he : ∀ i, Visible i → y i = m i := by
      intro i hi
      exact hf _ hi.1 (by have := hi.2; omega)
    have hsrc : ∀ z : Index a d, y (p+fromIx dir e z) = m (p+fromIx dir e z) := by
      intro z
      apply hf _ (.inr (h.fromBuf.seg.upper _))
      have hh := h.apart _ (fromIx_lt dir e z)
      have hbound := toIx_lt dir e x
      unfold Outside at hh
      omega
    have hm' := hm.move he h.fromSlot h.toSlot hsrc
    rw [hx] at hy
    obtain ⟨n, h₂, hv, hg⟩ := ih hm' (by omega) hy
    have hrun := Run.next (by omega : 4 < s) (by omega : m 4 ≠ 0) h₁ h₂
    rw [Nat.succ_mul, show k*(198+d*digitCost a)+(198+d*digitCost a)+3 =
      (194+d*digitCost a)+(k*(198+d*digitCost a)+3)+4 by omega]
    refine ⟨n, hrun, ?_, ?_⟩
    · intro z hz
      by_cases hzx : offset z = k
      · have hze := offset_injective (hzx.trans hx.symm)
        subst z
        apply (hg _ (.inr (h.toBuf.seg.upper _)) ?_).trans hout
        intro y hy he'
        have hxy := toIx_injective (Nat.add_left_cancel he')
        subst y
        omega
      · exact (hv z (by omega)).trans (hsrc z)
    · intro i hi hne
      exact (hg _ hi (fun z hz => hne z (by omega))).trans (hf _ hi (hne x (by omega)))

theorem transfer_run (h : Move dir e d s w src dst p q)
    (hm : Readable dir e d w src dst p q m) (hlen : Visible len)
    (hc : m len = (↑(a^d : ℕ))) :
    ∃ n, Run I l s w (transfer dir e src dst len) m n (transferCost a d) ∧
      (∀ x : Index a d, n (q+toIx dir e x) = m (p+fromIx dir e x)) ∧
      (∀ i, i < 4 ∨ 16 ≤ i →
        (∀ x : Index a d, i ≠ q+toIx dir e x) → n i = m i) := by
  have hs := h.fromBuf.visible
  have hw := (Nat.pow_le_pow_left (radix_le e) d).trans h.pow
  let x := Ram.set m 4 (↑(a^d : ℕ))
  have h₁ : Run I l s w (.atom (.copy 4 len)) m x 16 :=
    run_copy (by omega) (by have := hlen.2; omega) hc (by rwa [Int.natAbs_natCast])
  have hf : Fixed 4 16 m x := Fixed.update _ _ (by decide) (by decide)
  have hm' := hm.move (fun i hi => hf i hi.1) h.fromSlot h.toSlot
    (fun _ => hf.high (h.fromBuf.seg.upper _))
  obtain ⟨n, h₂, hn, hg⟩ := transfer_loop (I := I) (l := l) h hm' (le_refl (a^d))
    (set_same _ _ _)
  have hr := Run.seq h₁ h₂
  rw [show transferCost a d = 16+(a^d*(198+d*digitCost a)+3)+1 by unfold transferCost; omega]
  exact ⟨n, hr, fun z => (hn z (offset_lt _)).trans (hf.high (h.fromBuf.seg.upper _)),
    fun i hi hne => (hg _ hi (fun z _ => hne z)).trans (hf i hi)⟩

theorem compress_run {y : Vec R d} {V : ℕ}
    (h : Move .read e d s w src dst p q) (hsrc : m src = (p : ℤ)) (hdst : m dst = (q : ℤ))
    (hd : m 0 = (d : ℤ)) (hone : m 28 = 1)
    (hlen : Visible len) (hc : m len = (↑(a^d : ℕ)))
    (hy : Placed m p y) (hv : Bounded y V) (hw : V ≤ w) :
    ∃ n, Run I l s w (transfer .read e src dst len) m n (transferCost a d) ∧
      Placed n q (select e y) ∧ Frame 4 q (a^d) m n := by
  have hm : Readable .read e d w src dst p q m := by
    refine ⟨hsrc, hdst, hd, hone, ?_⟩
    intro x
    rw [fromIx, hy _]
    exact (hv _).trans hw
  obtain ⟨n, hr, hn, hf⟩ := transfer_run (I := I) (l := l) h hm hlen hc
  refine ⟨n, hr, fun x => (hn x).trans (hy _), ?_⟩
  intro i hi ho
  apply hf i hi
  intro x
  have hx := offset_lt x
  rw [toIx]
  unfold Outside at ho
  omega

end Word3.Stream
