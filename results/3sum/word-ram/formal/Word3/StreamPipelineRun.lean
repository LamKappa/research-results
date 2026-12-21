import Word3.StreamSpace

/-! Physical composition of three tail calls, their transposes, the two
    compact input basis changes, all frequencies, and the Q output basis. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l i j a b c o R d Y Z e N t h u v : ℕ}
    {P : Locations} {x : Index i d → Vec Y e} {y : Index j d → Vec Y e}

theorem headers_after_dual {g W p q A B : ℕ} (h₀ : 97 ≤ g)
    (hp : 97 ≤ p) (hq : 97 ≤ q) (hg : DualGuard g W p A q B m n)
    (hm : Headers P i j a b c o R d Y Z e m) :
    Headers P i j a b c o R d Y Z e n :=
  hm.move (fun k hk hh => hg k hk (.inl (by omega)) (.inl (by omega)) (.inl (by omega)))

theorem before_dual {g W p q A B r F : ℕ} {v : Fin F → Vec i d}
    (h₀ : 97 ≤ g) (hr : g+3*W ≤ r) (hp : r+F*i^d ≤ p) (hq : r+F*i^d ≤ q)
    (hg : DualGuard g W p A q B m n) (hx : Slab m r v) : Slab n r v := by
  intro k
  apply (hx k).move
  intro j hj
  have := block_lt k.isLt hj
  exact hg _ (by omega) (.inr (by omega)) (.inl (by omega)) (.inl (by omega))

theorem between_dual {g W p q A B r F : ℕ} {v : Fin F → Vec i d}
    (h₀ : 97 ≤ g) (hr : g+3*W ≤ r) (hp : p+A ≤ r) (hq : r+F*i^d ≤ q)
    (hg : DualGuard g W p A q B m n) (hx : Slab m r v) : Slab n r v := by
  intro k
  apply (hx k).move
  intro j hj
  have := block_lt k.isLt hj
  exact hg _ (by omega) (.inr (by omega)) (.inr (by omega)) (.inl (by omega))

theorem guards_compose (hl : Room s i j a b c o R d Y Z e P)
    {m₁ m₂ m₃ : Store}
    (h₁ : DualGuard P.core.work (Z^e) P.leftTemp (i^d*Z^e) P.core.srcA (Z^e*i^d) m m₁)
    (h₂ : DualGuard P.core.work (Z^e) P.rightTemp (j^d*Z^e) P.core.srcB (Z^e*j^d) m₁ m₂)
    (h₃ : ChainGuard P.core a b c o R d (Z^e) m₂ m₃)
    (h₄ : DualGuard P.core.work (Z^e) P.finalTemp (o^d*Z^e) P.result (o^d*Y^e) m₃ n) :
    FullGuard P R d o Y Z e m n := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hl
  intro k hk hv
  unfold workEnd at h1 hv
  apply (h₄ k hk ?_ ?_ ?_).trans
  · apply (h₃ k hk ?_ ?_ ?_ ?_ ?_).trans
    · apply (h₂ k hk ?_ ?_ ?_).trans
      · apply h₁ k hk <;> unfold Outside <;> omega
      all_goals unfold Outside; omega
    all_goals unfold Outside; omega
  all_goals unfold Outside; omega

theorem pipeline_run (T : Pipeline i j a b c o R Y Z)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h)
    (hl : Room s i j a b c o R d Y Z e P) (hsw : s ≤ w)
    (hw : N^T.width t h u v ≤ w) (hm : Headers P i j a b c o R d Y Z e m)
    (hx : Slab m P.left (numbered x)) (hy : Slab m P.right (numbered y))
    (hX : ∀ k, Bounded (x k) (N^u)) (hY : ∀ k, Bounded (y k) (N^v)) :
    T.code.size ≤ w ∧ ∃ n, Run I l s w T.code m n (T.ticks d e) ∧
      Slab n P.result (numbered (T.value x y)) ∧
      Headers P i j a b c o R d Y Z e n ∧ FullGuard P R d o Y Z e m n ∧
      SlabCap (numbered (T.value x y))
        (N^T.back.mode.outExp h (T.basisExp t h u v) (T.basisExp t h u v)) := by
  have he : ∀ k ≤ T.width t h u v, N^k ≤ w :=
    fun _ hh => (Nat.pow_le_pow_right (by omega) hh).trans hw
  have hcode := (fixed_le hN T.code.size).trans (he _ (by simp only [Pipeline.width]; omega))
  have hp₁ := he (T.front.width h t u u) (by simp only [Pipeline.width]; omega)
  have hp₂ := he (T.front.width h t v v) (by simp only [Pipeline.width]; omega)
  have hp₃ := he (T.main.width t h (T.front.mode.outExp h u u) (T.front.mode.outExp h v v))
    (by simp only [Pipeline.width]; omega)
  have hp₄ := he (T.back.width h t (T.basisExp t h u v) (T.basisExp t h u v))
    (by simp only [Pipeline.width]; omega)
  obtain ⟨hr₁,hr₂,hr₃⟩ := T.small d
  obtain ⟨l₁,t₁,l₂,t₂,l₃,l₄,t₄⟩ := hl.layouts hsw
  have hroom := hl
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hl
  unfold workEnd at h1
  obtain ⟨z₁,r₁,v₁,c₁,f₁⟩ := front_run (I := I) (l := l) T.front x
    hN hZ hz (hr₁.trans hr) hsw hp₁ (by decide : 29 ≤ 61) (by omega) l₁ t₁ hm.left hx hX
  have hm₁ := headers_after_dual h0 (by omega) (by omega) f₁ hm
  have hy' := before_dual h0 (by omega) h3 (by omega) f₁ hy
  obtain ⟨z₂,r₂,v₂,c₂,f₂⟩ := front_run (I := I) (l := l) T.front y
    hN hZ hz (hr₂.trans hr) hsw hp₂ (by decide : 29 ≤ 73) (by omega) l₂ t₂ hm₁.right hy' hY
  have hm₂ := headers_after_dual h0 (by omega) (by omega) f₂ hm₁
  have hx' := between_dual h0 (by omega) h5 h6 f₂ v₁
  obtain ⟨_,z₃,r₃,_,v₃,_,f₃⟩ := chain_run (I := I) (l := l) T.main ha hb hc hR
    hN hr hz l₃ hsw hp₃ hm₂.main hx' v₂ c₁ c₂
  have hm₃ : Headers P i j a b c o R d Y Z e z₃ := by
    apply hm₂.move
    intro k hlow hhigh
    exact f₃ _ hlow (.inl (by omega)) (.inl (by omega)) (.inl (by omega))
      (.inl (by omega)) (.inl (by omega))
  have c₃ := T.main.slabCap ha hb hc hR hr c₁ c₂
  obtain ⟨z₄,r₄,v₄,c₄,f₄⟩ := back_run (I := I) (l := l) T.back _
    hN hZ hz (hr₃.trans hr) hsw hp₄ (by decide : 29 ≤ 85) (by omega) l₄ t₄ hm₃.last v₃ c₃
  have hm₄ := headers_after_dual h0 (by omega) (by omega) f₄ hm₃
  have hrun := Run.seq r₁ (Run.seq r₂ (Run.seq r₃ r₄))
  have ht : T.ticks d e = frontTime T.front e (i^d) +
      (frontTime T.front e (j^d)+(T.main.ticks d (Z^e)+backTime T.back e (o^d)+1)+1)+1 := by
    unfold Pipeline.ticks; omega
  exact ⟨hcode,z₄,by rw [ht]; exact hrun,v₄,hm₄,guards_compose hroom f₁ f₂ f₃ f₄,c₄⟩

end Word3.Stream
