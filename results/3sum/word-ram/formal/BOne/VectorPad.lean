import BOne.MixBoth
import BOne.ReadCost
import Word3.StreamRect

/-! Sparse queries into a compact array. Membership in the image
of a fixed injection is checked one digit at a time. The inverse
is used only on a fixed finite alphabet and compiled as a table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace BOne.Arrays
open Word3 Word3.Ram Word3.Kron Word3.IntegerTable Word3.Denom
variable {X A U : Type} [Fintype A] [Fintype U] {r : ℕ} {C : Context X} {d : X → ℕ}
    {v : (x : X) → (Fin (d x) → A) → ℤ} {z : (x : X) → Vec r (d x)}

def padded (p : A ↪ Fin r) {d : X → ℕ}
    (v : (x : X) → (Fin (d x) → A) → ℤ) (x : X) : Vec r (d x) := pad (spread p _) (v x)

omit [Fintype A] in
theorem image (p : A ↪ Fin r) {i : (x : X) → Fin (d x) → A}
    (h : Series C i) : Series C (N:=d) (fun x => spread p _ (i x)) := h.map p

theorem pad_or [Nonempty A] (p : A ↪ Fin r) {n : ℕ}
    (w : (Fin n → A) → ℤ) (i : Index r n) :
    let l := Function.invFun p ∘ i
    (if spread p n l = i then w l else 0) = pad (spread p n) w i := by
  intro l
  split
  · rename_i e
    exact (pad_at _ w l).symm.trans (congrArg (pad (spread p n) w) e)
  · rename_i e
    symm
    apply pad_zero
    intro j u
    have h : j = l := by
      funext k
      change j k = Function.invFun p (i k)
      rw [←u,spread_at,Function.leftInverse_invFun p.injective]
    exact e (by rw [←h,u])

theorem Access.pad [Nonempty A] (h : Access C d v) (w : Width C d) (p : A ↪ Fin r) :
    Access C d (A:=Fin r) (padded p v) := by
  intro Y E π e j hj
  have a := hj.map (Function.invFun p)
  have b := Series.equal (w.pull e) (image p a) hj
  exact (Ram.Fast.ite b (h e _ a) (.const E 0)).change fun y => pad_or p (v (π y)) (j y)

omit [Fintype A] in
theorem Access.select (h : Access C d (A:=Fin r) z) (p : A ↪ Fin r) :
    Access C d (fun x i => z x (spread p _ i)) :=
  fun ⦃_ _ _⦄ e _ h₁ => h e _ (image p h₁)

omit [Fintype A] in
theorem Access.equal {u : (x : X) → (Fin (d x) → A) → ℤ}
    (h : Access C d v) (eq : ∀ x j, v x j = u x j) : Access C d u :=
  (show v = u from funext fun x => funext (eq x)) ▸ h

theorem unpadded (p : A ↪ Fin r) (q : U ↪ Fin r) (M : U → A → ℤ) {n : ℕ}
    (x : (Fin n → A) → ℤ) (i : Fin n → U) :
    action (Stream.rectangle p q M) (pad (spread p n) x) (spread q n i) =
      Stream.axisSum M x i := by
  rw [action,pad_mul,Stream.axisSum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [coeff,spread_at,Stream.rectangle_at,mul_comm]

end BOne.Arrays
