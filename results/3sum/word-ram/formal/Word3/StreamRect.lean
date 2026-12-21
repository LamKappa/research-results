import Word3.StreamTyped

/-!
A rectangular power with compact input and output widths. The unary
layout aliases the two read-only slab pointers. The rank rectangle is
padded only for the current row.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {A C : Type} [Fintype A] [Fintype C]
    {a c R d F N t f u : ℕ}

def rectangle (pa : A ↪ Fin R) (pc : C ↪ Fin R) (M : C → A → ℤ) : Mat R :=
  fun i j => Denom.pad pc (fun c => Denom.pad pa (M c) j) i

theorem rectangle_at (pa : A ↪ Fin R) (pc : C ↪ Fin R) (M : C → A → ℤ) (z : C) (x : A) :
    rectangle pa pc M (pc z) (pa x) = M z x := by rw [rectangle, Denom.pad_at, Denom.pad_at]

def axisSum (M : C → A → ℤ) (x : (Fin d → A) → ℤ) (z : Fin d → C) :=
  ∑ i, x i * ∏ j, M (z j) (i j)

def rectSpec (pa : A ↪ Fin R) (pc : C ↪ Fin R) (M : C → A → ℤ)
    (ea : A ≃ Fin a) (ec : C ≃ Fin c) : Spec a a c R where
  left := packedEmbedding ea pa
  right := packedEmbedding ea pa
  result := packedEmbedding ec pc
  mode := .one (rectangle pa pc M)

theorem rect_value (pa : A ↪ Fin R) (pc : C ↪ Fin R) (M : C → A → ℤ)
    (ea : A ≃ Fin a) (ec : C ≃ Fin c)
    (x : (Fin d → A) → ℤ) (z : Fin d → C) :
    (rectSpec pa pc M ea ec).value (packVec ea x) (packVec ea x) (coordinates ec d z) =
      axisSum M x z := by
  simp only [Spec.value, rectSpec, select, Mode.apply, spread_at, widen_eq, action]
  rw [Denom.pad_mul, axisSum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [coeff, IntegerTable.spread_at, rectangle_at, mul_comm]

theorem rect_run {D : Device} {m : Store} {g p z : ℕ}
    (pa : A ↪ Fin R) (pc : C ↪ Fin R) (M : C → A → ℤ)
    (ea : A ≃ Fin a) (ec : C ≃ Fin c) (x : Fin F → (Fin d → A) → ℤ)
    (hN : 2 ≤ N) (hR : 1 < R) (hr : R^d ≤ N^t) (hF : F ≤ N^f)
    (hx : ∀ i j, (x i j).natAbs ≤ N^u)
    (hl : Layout D.words g p p z a a c R d F) (hs : D.words ≤ D.limit)
    (hw : N^(rectSpec pa pc M ea ec).width t f u u ≤ D.limit)
    (hc : Header R d F g p p z m) (ha : At ea x m p) :
    let T := rectSpec pa pc M ea ec
    T.program.size ≤ D.limit ∧
    ∃ n, Run D.input D.length D.words D.limit T.program m n (T.ticks d F) ∧
      T.ticks d F ≤ 196+90*d+F*(windowFactor R*((d+1)*R^d)) ∧
      At ec (fun i => axisSum M (x i)) n z ∧ Header R d F g p p z n ∧
      Keeps g (R^d) z (F*c^d) m n := by
  let T := rectSpec pa pc M ea ec
  obtain ⟨hcode,_,hf,hfit⟩ := T.width_ok hN hR hr hF (le_refl (N^u)) (le_refl (N^u)) hw
  have hrow := (at_iff _ _ _ _).mp ha
  obtain ⟨n,hrun,hhead,ho,hframe⟩ := program_run (I := D.input) (l := D.length)
    hl hR hs hf hfit hc hrow hrow (bank_bound hx) (bank_bound hx)
  exact ⟨hcode,n,hrun,T.ticks_bound hR _ _,fun i j =>
    (ho i (coordinates ec d j)).trans (rect_value _ _ _ _ _ _ _),hhead,hframe⟩

def rectSpace (R d F a c : ℕ) := 29+3*R^d+F*(a^d+c^d)

theorem rect_layout (R a c d F : ℕ) :
    Layout (rectSpace R d F a c) 29 (leftBase R d) (leftBase R d)
      (rightBase R d F a) a a c R d F := by
  unfold rectSpace rightBase leftBase
  rw [Nat.mul_add F]
  constructor
  · unfold Buffer; omega
  · unfold Above boundary; omega
  · unfold Above boundary; omega
  · unfold Above boundary; omega
  · unfold Far; omega
  · unfold Far; omega

end Word3.Stream
