import Word3.Denom
import Word3.Rectangles

/-! Replace the three rational linear maps by three integer square
matrices, one for each direction of the physical transform. Zero
padding is used only within the current frequency. -/
noncomputable section
namespace Word3.IntegerTable
open Denom
open scoped Classical

structure Square (A C B : Type) (r : ℕ) where
  ia : A ↪ Fin r
  ib : B ↪ Fin r
  ic : C ↪ Fin r
  left : Kron.Mat r
  right : Kron.Mat r
  out : Kron.Mat r
  scale : ℕ
  pos : 0 < scale

variable {A C B : Type} {k r d : ℕ}

def Square.Valid (S : Square A C B r) (T : A → C → B → ℚ) :=
  ∀ a c b, (Kron.entry S.left S.right S.out (S.ic c) (S.ia a) (S.ib b) : ℚ) =
     S.scale * T a c b

variable [Fintype A] [Fintype C] [Fintype B]

theorem square {T : A → C → B → ℚ} {D : Table.Linear ℚ A C B k r}
    (h : D.Represents T)
    (ia : (Fin k → A) ↪ Fin r) (ic : (Fin k → C) ↪ Fin r) (ib : (Fin k → B) ↪ Fin r) :
    ∃ S : Square (Fin k → A) (Fin k → C) (Fin k → B) r,
      S.Valid (Table.lift T) ∧ S.ia = ia ∧ S.ib = ib ∧ S.ic = ic := by
  obtain ⟨a,ha,f,hf⟩ := clear2 D.left
  obtain ⟨b,hb,g,hg⟩ := clear2 D.right
  obtain ⟨c,hc,h',hh⟩ := clear2 D.out
  let S : Square (Fin k → A) (Fin k → C) (Fin k → B) r :=
    ⟨ia,ib,ic,fun i => pad ia (f i),fun i => pad ib (g i),
      fun u i => pad ic (h' i) u,a*b*c,Nat.mul_pos (Nat.mul_pos ha hb) hc⟩
  refine ⟨S, ?_, rfl,rfl,rfl⟩
  intro x y z
  rw [h x y z]
  simp only [Kron.entry, S,pad_at, Int.cast_sum, Int.cast_mul,hf,hg,hh,Nat.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def spread (e : A ↪ Fin r) (d : ℕ) : (Fin d → A) ↪ Kron.Index r d where
  toFun v i := e (v i)
  inj' _ _ h := funext fun i => e.injective (congrFun h i)

omit [Fintype A] in
@[simp] theorem spread_at (e : A ↪ Fin r) (a : Fin d → A) (i : Fin d) :
    spread e d a i = e (a i) := rfl

omit [Fintype A] [Fintype B] [Fintype C] in
theorem Square.power {T : A → C → B → ℚ} {S : Square A C B r} (hs : S.Valid T)
    (a : Fin d → A) (c : Fin d → C) (b : Fin d → B) :
    ((∏ i, Kron.entry S.left S.right S.out (S.ic (c i)) (S.ia (a i)) (S.ib (b i)) : ℤ) : ℚ) =
       (S.scale:ℚ)^d * Table.lift T a c b := by
  simp only [Int.cast_prod, hs _ _ _, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Table.lift]

omit [Fintype C] in
theorem doubled (S : Square A C B r) (x : (Fin d → A) → ℤ) (y : (Fin d → B) → ℤ)
    (c : Fin d → C) :
    Kron.contract S.left S.right S.out (pad (spread S.ia d) x) (pad (spread S.ib d) y)
      (spread S.ic d c) =
      ∑ a, ∑ b, (∏ i, Kron.entry S.left S.right S.out (S.ic (c i)) (S.ia (a i)) (S.ib (b i))) *
          (x a * y b) := by
  unfold Kron.contract
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [← mul_assoc, mul_right_comm _ (pad (spread S.ia d) x _), pad_mul]
  simp_rw [mul_right_comm _ (pad (spread S.ib d) y _)]
  rw [Finset.sum_comm]
  simp_rw [pad_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [spread_at]

def sum (T : A → C → B → ℚ) (x : (Fin d → A) → ℤ) (y : (Fin d → B) → ℤ)
    (c : Fin d → C) : ℚ :=
  ∑ a, ∑ b, Table.lift T a c b * (x a : ℚ) * (y b : ℚ)

omit [Fintype C] in
theorem exact_scaled {T : A → C → B → ℚ} (S : Square A C B r) (hs : S.Valid T)
    (x : (Fin d → A) → ℤ) (y : (Fin d → B) → ℤ) (c : Fin d → C) :
    (Kron.contract S.left S.right S.out (pad (spread S.ia d) x) (pad (spread S.ib d) y)
      (spread S.ic d c) : ℚ) = S.scale^d * sum T x y c := by
  rw [doubled, sum]
  simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Square.power hs]
  ring

omit [Fintype C] in
theorem recovered {T : A → C → B → ℚ} {S : Square A C B r} (hs : S.Valid T)
    {x : (Fin d → A) → ℤ} {y : (Fin d → B) → ℤ} {c : Fin d → C}
    {q : ℤ} (h : sum T x y c = (q:ℚ)) :
    Kron.contract S.left S.right S.out (pad (spread S.ia d) x) (pad (spread S.ib d) y)
      (spread S.ic d c) / (S.scale:ℤ)^d = q := by
  have hq := exact_scaled S hs x y c
  rw [h] at hq
  have hi : Kron.contract S.left S.right S.out (pad (spread S.ia d) x) (pad (spread S.ib d) y)
      (spread S.ic d c) = (S.scale:ℤ)^d * q := by exact_mod_cast hq
  rw [hi]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast S.pos.ne'))

end Word3.IntegerTable
