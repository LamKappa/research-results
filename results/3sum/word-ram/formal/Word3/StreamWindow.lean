import Word3.StreamMode

/-!
One invocation. The three vectors at g are reusable. Data from this invocation
cannot change any compact input or any other frequency's output.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a b c R d g p q z X Y N i : ℕ} {T : Spec a b c R}

def boundary (g R d : ℕ) := g+3*R^d

def Above (s E p n : ℕ) := E ≤ p ∧ p+n ≤ s

structure Window (s g p q z a b c R d : ℕ) : Prop where
  rank : Buffer s g (3*R^d)
  left : Above s (boundary g R d) p (a^d)
  right : Above s (boundary g R d) q (b^d)
  result : Above s (boundary g R d) z (c^d)

structure WindowRegs (a b c R d g p q z : ℕ) (m : Store) : Prop where
  ptr : Controls m d g (g+R^d) (g+2*R^d)
  sizes : Sizes R a b c d m
  left : m 25 = (p : ℤ)
  right : m 26 = (q : ℤ)
  out : m 27 = (z : ℤ)

def WindowFrame (g N z len : ℕ) (m n : Store) :=
  ∀ i, i < 4 ∨ 16 ≤ i → Outside i g (3*N) → Outside i z len → n i = m i

theorem WindowRegs.move (h : WindowRegs a b c R d g p q z m)
    (hf : ∀ i, Visible i → n i = m i) : WindowRegs a b c R d g p q z n := by
  refine ⟨h.ptr.move (fun i hi => hf i ⟨.inl hi, by omega⟩), ⟨?_,?_,?_,?_,?_⟩, ?_, ?_, ?_⟩
  · exact (hf 20 ⟨.inr (by decide), by decide⟩).trans h.sizes.big
  · exact (hf 21 ⟨.inr (by decide), by decide⟩).trans h.sizes.left
  · exact (hf 22 ⟨.inr (by decide), by decide⟩).trans h.sizes.right
  · exact (hf 23 ⟨.inr (by decide), by decide⟩).trans h.sizes.out
  · exact (hf 28 ⟨.inr (by decide), by decide⟩).trans h.sizes.one
  · exact (hf 25 ⟨.inr (by decide), by decide⟩).trans h.left
  · exact (hf 26 ⟨.inr (by decide), by decide⟩).trans h.right
  · exact (hf 27 ⟨.inr (by decide), by decide⟩).trans h.out

theorem Frame_keeps_regs {u L : ℕ} (h : WindowRegs a b c R d g p q z m)
    (hf : Frame 4 u L m n) (hu : 29 ≤ u) : WindowRegs a b c R d g p q z n :=
  h.move (fun _ hi => frame_visible hf hu hi)

def Spec.windowCost (T : Spec a b c R) (d : ℕ) :=
  expandCost R a d + (expandCost R b d + (T.mode.ticks d + transferCost c d+1)+1)+1

theorem window_run {x : Vec a d} {y : Vec b d}
    (hl : Window s g p q z a b c R d)
    (hR : 1 < R) (hsw : s ≤ w) (hw : T.mode.Fits w d X Y)
    (hm : WindowRegs a b c R d g p q z m)
    (hx : Placed m p x) (hy : Placed m q y) (hX : Bounded x X) (hY : Bounded y Y) :
    ∃ n, Run I l s w T.window m n (T.windowCost d) ∧
      Placed n z (T.value x y) ∧ WindowFrame g (R^d) z (c^d) m n := by
  obtain ⟨hr, h1, h2, h3⟩ := hw.inputs hR
  obtain ⟨hg,hg'⟩ := hl.rank
  obtain ⟨hpa,hpa'⟩ := hl.left
  obtain ⟨hpb,hpb'⟩ := hl.right
  obtain ⟨hpz,hpz'⟩ := hl.result
  unfold boundary at hpa hpb hpz
  have hpow : R^d ≤ w := by omega
  have ha : Move .pad T.left d s w 25 1 p g :=
    ⟨hR,hr,hpow,hsw,⟨.inr (by decide), by decide⟩,⟨.inl (by decide), by decide⟩,
     ⟨by omega,hpa'⟩,⟨hg, by change g+R^d ≤ s; omega⟩,
     fun j _ => .inr (by change g+R^d ≤ p+j; omega)⟩
  obtain ⟨m₁,hr₁,hx₁,hf₁⟩ := expand_run (I := I) (l := l) (len := 21)
    ha hm.left hm.ptr.2.1 hm.ptr.1 hm.sizes.one ⟨.inr (by decide),by decide⟩
    hm.sizes.left hm.sizes.big hx hX h1
  have hm₁ := Frame_keeps_regs hm hf₁ hg
  have hy₁ : Placed m₁ q y := hy.move (fun j _ => hf₁.high (by omega) (.inr (by omega)))
  have hb : Move .pad T.right d s w 26 2 q (g+R^d) :=
    ⟨hR,hr,hpow,hsw,⟨.inr (by decide), by decide⟩,⟨.inl (by decide), by decide⟩,
     ⟨by omega,hpb'⟩,⟨by omega, by change g+R^d+R^d ≤ s; omega⟩,
     fun j _ => .inr (by change g+R^d+R^d ≤ q+j; omega)⟩
  obtain ⟨m₂,hr₂,hy₂,hf₂⟩ := expand_run (I := I) (l := l) (len := 22)
    hb hm₁.right hm₁.ptr.2.2.1 hm₁.ptr.1 hm₁.sizes.one ⟨.inr (by decide),by decide⟩
    hm₁.sizes.right hm₁.sizes.big hy₁ hY h2
  have hm₂ := Frame_keeps_regs hm₁ hf₂ (by omega)
  have hx₂ : Placed m₂ g (widen T.left x) :=
    hx₁.move (fun j hj => hf₂.high (by omega) (.inl (by omega)))
  obtain ⟨m₃,hr₃,hv₃,hb₃,hf₃⟩ := Mode.run (I := I) (l := l) hR hl.rank hsw hw
    hm₂.ptr hx₂ hy₂ (widen_bounded T.left hX) (widen_bounded T.right hY)
  have hm₃ := Frame_keeps_regs hm₂ hf₃ hg
  have hc : Move .read T.result d s w 1 27 g z :=
    ⟨hR,hr,hpow,hsw,⟨.inl (by decide), by decide⟩,⟨.inr (by decide), by decide⟩,
     ⟨hg, by change g+R^d ≤ s; omega⟩,⟨by omega,hpz'⟩,
     fun j hj => .inl (by change j < R^d at hj; omega)⟩
  obtain ⟨n,hr₄,hout,hf₄⟩ := compress_run (I := I) (l := l) (len := 23)
    hc hm₃.ptr.2.1 hm₃.out hm₃.ptr.1 hm₃.sizes.one ⟨.inr (by decide),by decide⟩
    hm₃.sizes.out hv₃ hb₃ h3
  refine ⟨n, .seq hr₁ (.seq hr₂ (.seq hr₃ hr₄)), hout, ?_⟩
  intro j hj ho ht
  apply (hf₄ j hj ht).trans
  apply (hf₃ j hj ho).trans
  unfold Outside at ho
  exact (hf₂ j hj (by unfold Outside; omega)).trans (hf₁ j hj (by unfold Outside; omega))

end Word3.Stream
