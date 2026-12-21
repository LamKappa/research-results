import Word3.StreamChain

/-! Same-run composition of the three basis changes with the bilinear kernel. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l i j a b c o R d F N t u v f : ℕ}
    {x : Fin F → Vec i d} {y : Fin F → Vec j d} {P : Ports}

def ChainGuard (P : Ports) (a b c o R d F : ℕ) (m n : Store) :=
  ∀ q ≥ 29, Outside q P.work (3*R^d) → Outside q P.midA (F*a^d) →
    Outside q P.midB (F*b^d) → Outside q P.midC (F*c^d) → Outside q P.dst (F*o^d) →
      n q = m q

def chainFactor (a b c R : ℕ) :=
  windowFactor a + windowFactor b + windowFactor R + windowFactor c

theorem Chain.ticks_bound (T : Chain i j a b c o R) (ha : 1 < a) (hb : 1 < b)
    (hc : 1 < c) (hR : 1 < R) (d F : ℕ) :
    T.ticks d F ≤ 4*(196+90*d) + 555 + F*(chainFactor a b c R*((d+1)*R^d)) := by
  obtain ⟨h₁,h₂,h₃⟩ := T.legs d
  have h (r : ℕ) (hpow : r^d ≤ R^d) :
      F*(windowFactor r*((d+1)*r^d)) ≤ F*(windowFactor r*((d+1)*R^d)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow))
  have hu := (T.first.ticks_bound ha d F).trans (Nat.add_le_add_left (h a h₁) _)
  have hv := (T.second.ticks_bound hb d F).trans (Nat.add_le_add_left (h b h₂) _)
  have hm := T.core.ticks_bound hR d F
  have hz := (T.last.ticks_bound hc d F).trans (Nat.add_le_add_left (h c h₃) _)
  have he : F*(chainFactor a b c R*((d+1)*R^d)) =
      F*(windowFactor a*((d+1)*R^d)) + F*(windowFactor b*((d+1)*R^d)) +
      F*(windowFactor R*((d+1)*R^d)) + F*(windowFactor c*((d+1)*R^d)) := by
    unfold chainFactor; ring
  rw [he,Chain.ticks]
  omega

private theorem outside_smaller {q p n m : ℕ} (h : Outside q p n) (hm : m ≤ n) :
    Outside q p m := by unfold Outside at *; omega

theorem chain_run (T : Chain i j a b c o R) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hR : 1 < R) (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hF : F ≤ N^f)
    (hl : Allocation s i j a b c o R d F P)
    (hsw : s ≤ w) (hw : N^T.width t f u v ≤ w)
    (hm : Descriptors P a b c R d F m)
    (hx : Slab m P.srcA x) (hy : Slab m P.srcB y)
    (hX : SlabCap x (N^u)) (hY : SlabCap y (N^v)) :
    T.code.size ≤ w ∧ ∃ n, Run I l s w T.code m n (T.ticks d F) ∧
      T.ticks d F ≤ 4*(196+90*d)+555+F*(chainFactor a b c R*((d+1)*R^d)) ∧
      Slab n P.dst (fun i => T.value (x i) (y i)) ∧
      Descriptors P a b c R d F n ∧ ChainGuard P a b c o R d F m n := by
  have he : ∀ e ≤ T.width t f u v, N^e ≤ w :=
    fun _ h => (Nat.pow_le_pow_right (by omega) h).trans hw
  have hcode := (fixed_le hN T.code.size).trans (he _ (by simp only [Chain.width]; omega))
  have h1w := he (T.first.width t f u u) (by simp only [Chain.width]; omega)
  have h2w := he (T.second.width t f v v) (by simp only [Chain.width]; omega)
  have h3w := he (T.core.width t f (T.first.mode.outExp t u u) (T.second.mode.outExp t v v))
    (by simp only [Chain.width]; omega)
  have h4w := he (T.last.width t f (T.midExp t u v) (T.midExp t u v))
    (by simp only [Chain.width]; omega)
  obtain ⟨h₁,h₂,h₃⟩ := T.legs d
  obtain ⟨hl₁,hl₂,hl₃,hl₄⟩ := hl.layouts h₁ h₂ h₃
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hl
  obtain ⟨n₁,r₁,hx',hf₁⟩ := launch_run (I := I) (l := l) T.first hN ha
    (h₁.trans hr) hF (by decide) (by omega) hl₁ hsw h1w hm.first hx hx hX hX
  have hs₁ := hf₁.descriptors h0 (by omega) hm
  have hy' := hf₁.previous (by omega) (by omega) h3 hy
  obtain ⟨n₂,r₂,hy'',hf₂⟩ := launch_run (I := I) (l := l) T.second hN hb
    (h₂.trans hr) hF (by decide) (by omega) hl₂ hsw h2w hs₁.second hy' hy' hY hY
  have hs₂ := hf₂.descriptors h0 (by omega) hs₁
  have hx'' := hf₂.previous (by omega) (by omega) h4 hx'
  have hX' := T.first.slabCap ha (h₁.trans hr) hX hX
  have hY' := T.second.slabCap hb (h₂.trans hr) hY hY
  obtain ⟨n₃,r₃,hz,hf₃⟩ := launch_run (I := I) (l := l) T.core hN hR
    hr hF (by decide) (by omega) hl₃ hsw h3w hs₂.core hx'' hy'' hX' hY'
  have hs₃ := hf₃.descriptors h0 (by omega) hs₂
  have hZ := T.core.slabCap hR hr hX' hY'
  obtain ⟨n₄,r₄,hout,hf₄⟩ := launch_run (I := I) (l := l) T.last hN hc
    (h₃.trans hr) hF (by decide) (by omega) hl₄ hsw h4w hs₃.last hz hz hZ hZ
  have hs₄ := hf₄.descriptors h0 (by omega) hs₃
  have hrun := Run.seq r₁ (Run.seq r₂ (Run.seq r₃ r₄))
  have ht : T.ticks d F = T.first.ticks d F+138 +
      (T.second.ticks d F+138 + (T.core.ticks d F+138+(T.last.ticks d F+138)+1)+1)+1 := by
    unfold Chain.ticks; omega
  refine ⟨hcode,n₄,by rw [ht]; exact hrun,T.ticks_bound ha hb hc hR d F,hout,hs₄,?_⟩
  intro k hk hg hwa hwb hwc hwo
  exact (hf₄ k hk (outside_smaller hg (by omega)) hwo).trans
    ((hf₃ k hk hg hwc).trans ((hf₂ k hk (outside_smaller hg (by omega)) hwb).trans
      (hf₁ k hk (outside_smaller hg (by omega)) hwa)))

end Word3.Stream
