import Word3.StreamLayout

/-! Descending frequency loop. The only rank-sized allocations are at the
    original three pointers. The induction preserves every compact input and
    every completed output that has not been revisited. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a b c R d g p q z X Y F k N E : ℕ}
    {T : Spec a b c R} {x : Fin F → Vec a d} {y : Fin F → Vec b d}

def Slab (m : Store) (p : ℕ) (x : Fin F → Vec a d) :=
  ∀ i : Fin F, Placed m (p+i.val*a^d) (x i)

def SlabCap (x : Fin F → Vec a d) (X : ℕ) := ∀ i, Bounded (x i) X

def Keeps (g N z len : ℕ) (m n : Store) :=
  ∀ i, Public i → Outside i g (3*N) → Outside i z len → n i = m i

def Spec.ticks (T : Spec a b c R) (d F : ℕ) :=
  196+90*d+F*(T.windowCost d+125)

theorem Slab.move (hx : Slab m p x) (ha : E ≤ p) (he : ∀ i ≥ E, n i = m i) :
    Slab n p x := by
  intro j
  exact (hx j).move (fun i _ => he _ (by omega))

theorem Far.before_output (hf : Far p z (F*a^d) (F*c^d))
    (hk : k < F) (i : Fin F) {j : ℕ} (hj : j < a^d) :
    Outside (p+i.val*a^d+j) (z+k*c^d) (c^d) := by
  have hi := block_lt i.isLt hj
  have hh := Nat.mul_le_mul_right (c^d) hk
  rw [Nat.succ_mul] at hh
  unfold Outside
  unfold Far at hf
  omega

theorem Slab.keep (hi : Slab m p x) (ha : Above s (boundary g R d) p (F*a^d))
    (hg : 29 ≤ g) (hf : Far p z (F*a^d) (F*c^d)) (hk : k < F)
    (he : Keeps g (R^d) (z+k*c^d) (c^d) m n) : Slab n p x := by
  have h := ha.1
  unfold boundary at h
  intro i
  apply (hi i).move
  intro j hj
  exact he _ (.inr (.inr (by omega))) (.inr (by omega)) (hf.before_output hk i hj)

theorem frequency_run (hl : Layout s g p q z a b c R d F)
    (hR : 1 < R) (hsw : s ≤ w) (hF : F ≤ w) (hk : k < F)
    (hw : T.mode.Fits w d X Y)
    (hm : Cursor R d a b c F g p q z (k+1) m)
    (hx : Slab m p x) (hy : Slab m q y) (hX : SlabCap x X) (hY : SlabCap y Y) :
    ∃ n, Run I l s w (.seq advance T.window) m n (T.windowCost d+121) ∧
      Cursor R d a b c F g p q z k n ∧
      Placed n (z+k*c^d) (T.value (x ⟨k,hk⟩) (y ⟨k,hk⟩)) ∧
      Keeps g (R^d) (z+k*c^d) (c^d) m n := by
  obtain ⟨u,hr₁,hcu,hreg,hf⟩ := advance_run (I := I) (l := l) hl hsw hF hk hm
  have hg := hl.rank.1
  have hp := hl.left.1
  have hq := hl.right.1
  have hz := hl.result.1
  unfold boundary at hp hq hz
  let i : Fin F := ⟨k,hk⟩
  have hxu : Placed u (p+k*a^d) (x i) :=
    (hx i).move (fun _ _ => hf _ (.inr (.inr (by omega))))
  have hyu : Placed u (q+k*b^d) (y i) :=
    (hy i).move (fun _ _ => hf _ (.inr (.inr (by omega))))
  obtain ⟨n,hr₂,hn,hg'⟩ := window_run (I := I) (l := l) (hl.slice hk) hR hsw hw hreg
    hxu hyu (hX i) (hY i)
  rw [show T.windowCost d+121 = 120+T.windowCost d+1 by omega]
  refine ⟨n, .seq hr₁ hr₂, hcu.move ?_, hn, ?_⟩
  · intro j hj
    have := hj.2
    exact hg' _ hj.1 (.inl (by omega)) (.inl (by omega))
  · intro j hj ho hz'
    have hi : j < 4 ∨ 16 ≤ j := by unfold Public at hj; omega
    exact (hg' j hi ho hz').trans (hf j hj)

theorem frequency_loop (hl : Layout s g p q z a b c R d F)
    (hR : 1 < R) (hsw : s ≤ w) (hF : F ≤ w) (hk : k ≤ F)
    (hw : T.mode.Fits w d X Y)
    (hm : Cursor R d a b c F g p q z k m)
    (hx : Slab m p x) (hy : Slab m q y) (hX : SlabCap x X) (hY : SlabCap y Y) :
    ∃ n, Run I l s w (.loop 24 (.seq advance T.window)) m n
        (k*(T.windowCost d+125)+3) ∧
      Cursor R d a b c F g p q z 0 n ∧
      (∀ i : Fin F, i.val < k → Placed n (z+i.val*c^d) (T.value (x i) (y i))) ∧
      Keeps g (R^d) z (k*c^d) m n := by
  have hs := hl.rank.visible
  have hg := hl.rank.1
  have hz := hl.result.1
  unfold boundary at hz
  induction k generalizing m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨m, .stop (by omega) hm.count, hm, by simp, fun _ _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨u,hr₁,hcu,hout,hf⟩ := frequency_run (I := I) (l := l)
      hl hR hsw hF hk hw hm hx hy hX hY
    have hxu := hx.keep hl.left hg hl.storeLeft hk hf
    have hyu := hy.keep hl.right hg hl.storeRight hk hf
    obtain ⟨n,hr₂,hcn,hout',hf'⟩ := ih (by omega) hcu hxu hyu
    have hmore : m 24 ≠ 0 := by rw [hm.count]; omega
    have hrun := Run.next (by omega : 24 < s) hmore hr₁ hr₂
    rw [Nat.succ_mul, show k*(T.windowCost d+125)+(T.windowCost d+125)+3 =
      (T.windowCost d+121)+(k*(T.windowCost d+125)+3)+4 by omega]
    refine ⟨n, hrun, hcn, ?_, ?_⟩
    · intro i hi
      by_cases he : i.val = k
      · have hi' : i = ⟨k,hk⟩ := Fin.ext he
        subst i
        exact hout.move (fun j hj => hf' _ (.inr (.inr (by omega))) (.inr (by omega))
          (.inr (by omega)))
      · exact hout' i (by omega)
    · intro i hi ho hv
      unfold Outside at hv
      rw [Nat.succ_mul] at hv
      exact (hf' _ hi ho (by unfold Outside; omega)).trans
        (hf _ hi ho (by unfold Outside; omega))

theorem program_run (hl : Layout s g p q z a b c R d F)
    (hR : 1 < R) (hsw : s ≤ w) (hF : F ≤ w) (hw : T.mode.Fits w d X Y)
    (hm : Header R d F g p q z m)
    (hx : Slab m p x) (hy : Slab m q y) (hX : SlabCap x X) (hY : SlabCap y Y) :
    ∃ n, Run I l s w T.program m n (T.ticks d F) ∧
      Header R d F g p q z n ∧ Slab n z (fun i => T.value (x i) (y i)) ∧
      Keeps g (R^d) z (F*c^d) m n := by
  have hg := hl.rank.1
  have hg' := hl.rank.2
  have hp := hl.left.1
  have hq := hl.right.1
  unfold boundary at hp hq
  have hs : SizesFit s w R a b c d := ⟨hsw,hl.rank.visible,hR,radix_le T.left,
    radix_le T.right,radix_le T.result,(hw.inputs hR).1,by omega⟩
  obtain ⟨u,hr₁,hsz,hcnt,hf⟩ := start_run (I := I) (l := l) hs hm.ptr.1 hm.freq hF
  have hu : Cursor R d a b c F g p q z F u :=
    ⟨hm.move (fun _ _ hi => hf _ hi),hsz,hcnt⟩
  have hxu := hx.move (by omega : 29 ≤ p) (fun _ hi => hf _ (.inr (.inr hi)))
  have hyu := hy.move (by omega : 29 ≤ q) (fun _ hi => hf _ (.inr (.inr hi)))
  obtain ⟨n,hr₂,hn,hout,hg'⟩ := frequency_loop (I := I) (l := l)
    hl hR hsw hF le_rfl hw hu hxu hyu hX hY
  rw [show T.ticks d F = (192+90*d)+(F*(T.windowCost d+125)+3)+1 by unfold Spec.ticks; omega]
  exact ⟨n,.seq hr₁ hr₂,hn.toHeader,fun i => hout i i.isLt,
    fun i hi ho hv => (hg' i hi ho hv).trans (hf _ hi)⟩

end Word3.Stream
