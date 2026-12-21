import Word3.StreamGrowth

/-!
Launch a physical pass from a fixed eight-word descriptor. The command
performs the register copies. Descriptors remain outside the data window
and can be reused. Slots 0..28 are scratch for the composed calls.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a b c R d g p q z X Y F N t f u v slot : ℕ}
    {T : Spec a b c R} {x : Fin F → Vec a d} {y : Fin F → Vec b d}

def loadHeader (slot : ℕ) := line [
  .copy 0 slot, .copy 1 (slot+1), .copy 2 (slot+2), .copy 3 (slot+3),
  .copy 16 (slot+4), .copy 17 (slot+5), .copy 18 (slot+6), .copy 19 (slot+7)]

def Spec.launch (T : Spec a b c R) (slot : ℕ) : Code := .seq (loadHeader slot) T.program

structure Descriptor (slot R d F g p q z : ℕ) (m : Store) : Prop where
  depth : m slot = (d : ℤ)
  rankA : m (slot+1) = (g : ℤ)
  rankB : m (slot+2) = (↑(g+R^d : ℕ))
  rankT : m (slot+3) = (↑(g+2*R^d : ℕ))
  count : m (slot+4) = (F : ℤ)
  srcA : m (slot+5) = (p : ℤ)
  srcB : m (slot+6) = (q : ℤ)
  dst : m (slot+7) = (z : ℤ)

def Guard (g N z L : ℕ) (m n : Store) :=
  ∀ i ≥ 29, Outside i g (3*N) → Outside i z L → n i = m i

theorem Descriptor.move (h : Descriptor slot R d F g p q z m)
    (hf : ∀ i, slot ≤ i → i < slot+8 → n i = m i) : Descriptor slot R d F g p q z n :=
  ⟨(hf _ (by omega) (by omega)).trans h.depth, (hf _ (by omega) (by omega)).trans h.rankA,
   (hf _ (by omega) (by omega)).trans h.rankB, (hf _ (by omega) (by omega)).trans h.rankT,
   (hf _ (by omega) (by omega)).trans h.count, (hf _ (by omega) (by omega)).trans h.srcA,
   (hf _ (by omega) (by omega)).trans h.srcB, (hf _ (by omega) (by omega)).trans h.dst⟩

theorem loadHeader_run (hl : Layout s g p q z a b c R d F)
    (hsw : s ≤ w) (hR : 1 < R) (hF : F ≤ w)
    (hslot : 29 ≤ slot) (hhigh : slot+8 ≤ g) (hm : Descriptor slot R d F g p q z m) :
    ∃ n, Run I l s w (loadHeader slot) m n 137 ∧ Header R d F g p q z n ∧
      ∀ i ≥ 29, n i = m i := by
  have hg := hl.rank.2
  have hp := hl.left.2
  have hq := hl.right.2
  have hz := hl.result.2
  have hd := fit_depth hR d
  let x₁ := Ram.set m 0 (d : ℤ)
  let x₂ := Ram.set x₁ 1 (g : ℤ)
  let x₃ := Ram.set x₂ 2 (↑(g+R^d : ℕ))
  let x₄ := Ram.set x₃ 3 (↑(g+2*R^d : ℕ))
  let x₅ := Ram.set x₄ 16 (F : ℤ)
  let x₆ := Ram.set x₅ 17 (p : ℤ)
  let x₇ := Ram.set x₆ 18 (q : ℤ)
  let x₈ := Ram.set x₇ 19 (z : ℤ)
  have f₁ : Fixed 0 29 m x₁ := Fixed.update _ _ (by decide) (by decide)
  have f₂ : Fixed 0 29 m x₂ := f₁.trans (Fixed.update _ _ (by decide) (by decide))
  have f₃ : Fixed 0 29 m x₃ := f₂.trans (Fixed.update _ _ (by decide) (by decide))
  have f₄ : Fixed 0 29 m x₄ := f₃.trans (Fixed.update _ _ (by decide) (by decide))
  have f₅ : Fixed 0 29 m x₅ := f₄.trans (Fixed.update _ _ (by decide) (by decide))
  have f₆ : Fixed 0 29 m x₆ := f₅.trans (Fixed.update _ _ (by decide) (by decide))
  have f₇ : Fixed 0 29 m x₇ := f₆.trans (Fixed.update _ _ (by decide) (by decide))
  have f₈ : Fixed 0 29 m x₈ := f₇.trans (Fixed.update _ _ (by decide) (by decide))
  have h₁ : Run I l s w (.atom (.copy 0 slot)) m x₁ 16 :=
    run_copy (by omega) (by omega) hm.depth (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I l s w (.atom (.copy 1 (slot+1))) x₁ x₂ 16 :=
    run_copy (by omega) (by omega) ((f₁.high (by omega)).trans hm.rankA)
      (by rw [Int.natAbs_natCast]; omega)
  have h₃ : Run I l s w (.atom (.copy 2 (slot+2))) x₂ x₃ 16 :=
    run_copy (by omega) (by omega) ((f₂.high (by omega)).trans hm.rankB)
      (by rw [Int.natAbs_natCast]; omega)
  have h₄ : Run I l s w (.atom (.copy 3 (slot+3))) x₃ x₄ 16 :=
    run_copy (by omega) (by omega) ((f₃.high (by omega)).trans hm.rankT)
      (by rw [Int.natAbs_natCast]; omega)
  have h₅ : Run I l s w (.atom (.copy 16 (slot+4))) x₄ x₅ 16 :=
    run_copy (by omega) (by omega) ((f₄.high (by omega)).trans hm.count)
      (by rw [Int.natAbs_natCast]; omega)
  have h₆ : Run I l s w (.atom (.copy 17 (slot+5))) x₅ x₆ 16 :=
    run_copy (by omega) (by omega) ((f₅.high (by omega)).trans hm.srcA)
      (by rw [Int.natAbs_natCast]; omega)
  have h₇ : Run I l s w (.atom (.copy 18 (slot+6))) x₆ x₇ 16 :=
    run_copy (by omega) (by omega) ((f₆.high (by omega)).trans hm.srcB)
      (by rw [Int.natAbs_natCast]; omega)
  have h₈ : Run I l s w (.atom (.copy 19 (slot+7))) x₇ x₈ 16 :=
    run_copy (by omega) (by omega) ((f₇.high (by omega)).trans hm.dst)
      (by rw [Int.natAbs_natCast]; omega)
  refine ⟨x₈, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆
    (.seq h₇ (.seq h₈ .skip))))))), ?_, fun _ hi => f₈.high hi⟩
  constructor <;> simp [Controls,x₈,x₇,x₆,x₅,x₄,x₃,x₂,x₁,Ram.set]

theorem launch_run (T : Spec a b c R) (hN : 2 ≤ N) (hR : 1 < R)
    (hr : R^d ≤ N^t) (hF : F ≤ N^f) (hslot : 29 ≤ slot) (hhigh : slot+8 ≤ g)
    (hl : Layout s g p q z a b c R d F) (hsw : s ≤ w)
    (hw : N^T.width t f u v ≤ w)
    (hm : Descriptor slot R d F g p q z m)
    (hx : Slab m p x) (hy : Slab m q y) (hX : SlabCap x (N^u)) (hY : SlabCap y (N^v)) :
    ∃ n, Run I l s w (T.launch slot) m n (T.ticks d F+138) ∧
      Slab n z (fun i => T.value (x i) (y i)) ∧ Guard g (R^d) z (F*c^d) m n := by
  obtain ⟨_,_,hf,hfit⟩ := T.width_ok hN hR hr hF (le_refl (N^u)) (le_refl (N^v)) hw
  obtain ⟨m₁,h₁,hh,he⟩ := loadHeader_run (I := I) (l := l) hl hsw hR hf hslot hhigh hm
  have hp := hl.left.1
  have hq := hl.right.1
  unfold boundary at hp hq
  obtain ⟨n,h₂,_,hout,hkeep⟩ := program_run (I := I) (l := l) hl hR hsw hf hfit hh
    (hx.move (by omega) he) (hy.move (by omega) he) hX hY
  rw [show T.ticks d F+138 = 137+T.ticks d F+1 by omega]
  exact ⟨n,.seq h₁ h₂,hout,
    fun i hi ha hb => (hkeep _ (.inr (.inr hi)) ha hb).trans (he _ hi)⟩

end Word3.Stream
