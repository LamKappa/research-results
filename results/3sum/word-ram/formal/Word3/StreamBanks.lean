import Word3.StreamRect
import Word3.Alphabet

/-!
Physical front and back banks on any explicitly numbered axis set, including
Fin d × Fin k and the tail positions. The second pointer aliases the first.
No division by the common scale occurs in a bank transform.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron Word3.Transform Word3.Banks

variable {G W I A C : Type} [Fintype G] [Fintype W] [DecidableEq G]
    {op : G → G → G} {K : Kernel G W op} {a c R d F N t f u : ℕ}

def includeAxis (ea : A ≃ Fin a) (h : a ≤ R) : A ↪ Fin R where
  toFun x := ⟨(ea x).val, (ea x).isLt.trans_le h⟩
  inj' _ _ e := ea.injective (Fin.ext (congrArg (@Fin.val R) e))

def order (e : Fin d ≃ I) (A : Type) : (Fin d → A) ≃ (I → A) where
  toFun x i := x (e.symm i)
  invFun x i := x (e i)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

def arranged (e : Fin d ≃ I) (x : (I → A) → ℤ) : (Fin d → A) → ℤ :=
  fun j => x (order e A j)

variable [Fintype I] [DecidableEq I]

theorem axisSum_order [Fintype A] (e : Fin d ≃ I) (M : C → A → ℤ)
    (x : (I → A) → ℤ) (y : Fin d → C) :
    axisSum M (arranged e x) y =
      ∑ j, x j * ∏ i, M (order e C y i) (j i) := by
  apply Fintype.sum_equiv (order e A)
  intro j
  unfold arranged
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp [order]

theorem forward_value (e : Fin d ≃ I) (M : Map K) (x : (I → G) → ℤ) :
    axisSum M.front (arranged e x) = arranged e (fwd (M.axes I) x) := by
  funext y
  rw [axisSum_order]
  rfl

omit [Fintype G] in
theorem backward_value (e : Fin d ≃ I) (M : Map K) (x : (I → W) → ℤ) :
    axisSum M.back (arranged e x) = arranged e (rev (M.axes I) x) := by
  funext y
  rw [axisSum_order]
  rfl

theorem forward_run {D : Device} {m : Store} {g p z : ℕ}
    (M : Map K) (e : Fin d ≃ I) (pa : G ↪ Fin R) (pc : W ↪ Fin R)
    (ea : G ≃ Fin a) (ec : W ≃ Fin c) (x : Fin F → (I → G) → ℤ)
    (hN : 2 ≤ N) (hR : 1 < R) (hr : R^d ≤ N^t) (hF : F ≤ N^f)
    (hx : ∀ i j, (x i j).natAbs ≤ N^u)
    (hl : Layout D.words g p p z a a c R d F) (hs : D.words ≤ D.limit)
    (hw : N^(rectSpec pa pc M.front ea ec).width t f u u ≤ D.limit)
    (hc : Header R d F g p p z m) (ha : At ea (fun i => arranged e (x i)) m p) :
    let T := rectSpec pa pc M.front ea ec
    T.program.size ≤ D.limit ∧
    ∃ n, Run D.input D.length D.words D.limit T.program m n (T.ticks d F) ∧
      T.ticks d F ≤ 196+90*d+F*(windowFactor R*((d+1)*R^d)) ∧
      At ec (fun i => arranged e (fwd (M.axes I) (x i))) n z ∧ Header R d F g p p z n ∧
      Keeps g (R^d) z (F*c^d) m n := by
  obtain ⟨hc',n,hrun,ht,hn,hhead,hkeep⟩ := rect_run (D := D)
    pa pc M.front ea ec (fun i => arranged e (x i)) hN hR hr hF
    (fun i j => hx i (order e G j)) hl hs hw hc ha
  refine ⟨hc',n,hrun,ht,?_,hhead,hkeep⟩
  simpa only [forward_value] using hn

theorem backward_run {D : Device} {m : Store} {g p z : ℕ}
    (M : Map K) (e : Fin d ≃ I) (pa : W ↪ Fin R) (pc : G ↪ Fin R)
    (ea : W ≃ Fin a) (ec : G ≃ Fin c) (x : Fin F → (I → W) → ℤ)
    (hN : 2 ≤ N) (hR : 1 < R) (hr : R^d ≤ N^t) (hF : F ≤ N^f)
    (hx : ∀ i j, (x i j).natAbs ≤ N^u)
    (hl : Layout D.words g p p z a a c R d F) (hs : D.words ≤ D.limit)
    (hw : N^(rectSpec pa pc M.back ea ec).width t f u u ≤ D.limit)
    (hc : Header R d F g p p z m) (ha : At ea (fun i => arranged e (x i)) m p) :
    let T := rectSpec pa pc M.back ea ec
    T.program.size ≤ D.limit ∧
    ∃ n, Run D.input D.length D.words D.limit T.program m n (T.ticks d F) ∧
      T.ticks d F ≤ 196+90*d+F*(windowFactor R*((d+1)*R^d)) ∧
      At ec (fun i => arranged e (rev (M.axes I) (x i))) n z ∧ Header R d F g p p z n ∧
      Keeps g (R^d) z (F*c^d) m n := by
  obtain ⟨hc',n,hrun,ht,hn,hhead,hkeep⟩ := rect_run (D := D)
    pa pc M.back ea ec (fun i => arranged e (x i)) hN hR hr hF
    (fun i j => hx i (order e W j)) hl hs hw hc ha
  refine ⟨hc',n,hrun,ht,?_,hhead,hkeep⟩
  simpa only [backward_value] using hn

end Word3.Stream
