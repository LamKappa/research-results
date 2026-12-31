import BOne.ScoreMap
import Word3.StreamRect

/-! Prefix slicing for a rectangular linear transform. The remaining
output coordinates are obtained by the same matrix in each direction.
Only the remaining symbols are padded to the local output alphabet. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 500000
open scoped Classical
namespace BOne.Tile
open Word3.Stream Finset

variable {X Y : Type} [Fintype X] {a c : ℕ} (M : Y → X → ℤ)

def shorten (head : Fin a → Y) (x : (Fin (a+c) → X) → ℤ) (w : Fin c → X) :=
  ∑ z : Fin a → X, x (Fin.append z w) * ∏ i, M (head i) (z i)

theorem direct (head : Fin a → Y) (x : (Fin (a+c) → X) → ℤ) (tail : Fin c → Y) :
    axisSum M (shorten M head x) tail = axisSum M x (Fin.append head tail) := by
  unfold axisSum shorten
  simp only [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [←Equiv.sum_comp (Fin.appendEquiv a c (α:=X)),Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => sum_congr rfl fun t _ => ?_
  change _ = x (Fin.append h t) * ∏ j, M (Fin.append head tail j) (Fin.append h t j)
  rw [Fin.prod_univ_add,mul_assoc]
  simp

theorem scaled {L : Y → X → ℚ} {d : ℕ} (h : ∀ i j, (M i j:ℚ) = d*L i j)
    {x : (Fin (a+c) → X) → ℤ} {u : (Fin (a+c) → X) → ℚ}
    (hx : ∀ z, (x z:ℚ) = u z) (head : Fin a → Y) (tail : Fin c → Y) :
    (axisSum M (shorten M head x) tail:ℚ) =
      (d:ℚ)^(a+c)*Score.axis L u (Fin.append head tail) := by
  rw [direct,axisSum,Score.axis]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod,h,hx,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable [Fintype Y]

def dot (a c : ℕ) (x : (Fin (a+c) → X) → ℤ) (f : (Fin (a+c) → Y) → ℤ) :=
  ∑ head : Fin a → Y, ∑ tail : Fin c → Y,
     f (Fin.append head tail) * axisSum M (shorten M head x) tail

theorem scaled_dot {L : Y → X → ℚ} {d h : ℕ} (hm : ∀ i j, (M i j:ℚ) = d*L i j)
    {x : (Fin (a+c) → X) → ℤ} {u : (Fin (a+c) → X) → ℚ}
    (hx : ∀ z, (x z:ℚ) = u z)
    {f : (Fin (a+c) → Y) → ℤ} {g : (Fin (a+c) → Y) → ℚ}
    (hf : ∀ z, (f z:ℚ) = h*g z) :
    (dot M a c x f:ℚ) = (h:ℚ)*d^(a+c) * ∑ z, g z * Score.axis L u z := by
  unfold dot
  conv_rhs =>
    rw [←Equiv.sum_comp (Fin.appendEquiv a c (α:=Y)),Fintype.sum_prod_type]
  simp only [Int.cast_sum,Int.cast_mul,scaled M hm hx,hf,mul_sum]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  change _ = (h:ℚ)*d^(a+c) * (g (Fin.append v w) * Score.axis L u (Fin.append v w))
  ring

/-- The suffix execution uses preloaded shortened input. -/
theorem run {R u v n z t g : ℕ} {D : Word3.Ram.Device} {m : Word3.Ram.Store}
    (head : Fin a → Y) (x : (Fin (a+c) → X) → ℤ)
    (ex : X ≃ Fin (Fintype.card X)) (ey : Y ≃ Fin (Fintype.card Y))
    (px : X ↪ Fin R) (py : Y ↪ Fin R)
    (hn : 2 ≤ n) (hR : 1 < R) (hr : R^c ≤ n^t)
    (hx : ∀ j, (shorten M head x j).natAbs ≤ n^u)
    (hl : Word3.Stream.Layout D.words g v v z (Fintype.card X) (Fintype.card X) (Fintype.card Y) R c 1)
    (hs : D.words ≤ D.limit)
    (hw : n^(rectSpec px py M ex ey).width t 0 u u ≤ D.limit)
    (hc : Header R c 1 g v v z m)
    (ha : At ex (fun _ : Fin 1 => shorten M head x) m v) :
    let T := rectSpec px py M ex ey
    T.program.size ≤ D.limit ∧
    ∃ out, Word3.Ram.Run D.input D.length D.words D.limit T.program m out (T.ticks c 1) ∧
      T.ticks c 1 ≤ 196+90*c+windowFactor R*((c+1)*R^c) ∧
      At ey (fun _ : Fin 1 => fun q : Fin c → Y => axisSum M x (Fin.append head q)) out z ∧
      Header R c 1 g v v z out ∧ Keeps g (R^c) z ((Fintype.card Y)^c) m out := by
  obtain ⟨hz,o,hRun,ht,he,hd,hkeep⟩ := rect_run px py M ex ey
    (fun _ : Fin 1 => shorten M head x) hn hR hr (by simp : 1 ≤ n^0)
      (fun _ j => hx j) hl hs hw hc ha
  have hh : axisSum M (shorten M head x) = (fun q : Fin c → Y => axisSum M x (Fin.append head q)) :=
    funext fun q => direct M head x q
  rw [hh] at he
  exact ⟨hz,o,hRun,by simpa only [one_mul] using ht,he,hd,by simpa only [one_mul] using hkeep⟩

end BOne.Tile
