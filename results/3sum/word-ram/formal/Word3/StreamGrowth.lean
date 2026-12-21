import Word3.StreamPack

/-! Signed output caps for composing physical calls. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {a b c R d X Y N t u v F : ℕ}
    {x : Vec a d} {y : Vec b d} {T : Spec a b c R}

theorem intProd {ι : Type} {s : Finset ι} {f : ι → ℤ} {M : ℕ}
    (h : ∀ i ∈ s, (f i).natAbs ≤ M) : (∏ i ∈ s, f i).natAbs ≤ M^s.card := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Int.natAbs_mul, Finset.card_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (h i (by simp)) (ih (fun j hj => h _ (by simp [hj])))

theorem action_bound (M : Mat R) {x : Vec R d} (hx : Bounded x X) :
    Bounded (action M x) (X*growth R (magnitude M) d) := by
  intro i
  unfold action
  apply (Int.natAbs_sum_le _ _).trans
  have hb := Finset.sum_le_card_nsmul (Finset.univ : Finset (Index R d))
    (fun j => (coeff M i j * x j).natAbs) (magnitude M^d*X) (by
      intro j _
      rw [Int.natAbs_mul]
      refine Nat.mul_le_mul ?_ (hx j)
      have h : (coeff M i j).natAbs ≤ (magnitude M)^(Finset.univ : Finset (Fin d)).card :=
        intProd (fun _ _ => (magnitude_bound M).2 _ _)
      simpa using h)
  simp only [Finset.card_univ, Index, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at hb
  apply hb.trans_eq
  unfold growth
  rw [Nat.mul_pow]
  ring

theorem Mode.apply_bound (op : Mode R) {x y : Vec R d} (hx : Bounded x X) (hy : Bounded y Y) :
    Bounded (op.apply x y) (op.limit d X Y) := by
  cases op with
  | one M => exact action_bound M hx
  | three A B C =>
    rw [Mode.apply, ← tensor_eq_contract, tensor]
    apply action_bound
    intro i
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (action_bound A hx i) (action_bound B hy i)

theorem Spec.value_bound (T : Spec a b c R) (hx : Bounded x X) (hy : Bounded y Y) :
    Bounded (T.value x y) (T.mode.limit d X Y) := by
  intro i
  exact T.mode.apply_bound (widen_bounded T.left hx) (widen_bounded T.right hy) (spread T.result d i)

def Mode.outExp (op : Mode R) (t u v : ℕ) := match op with
  | .one M => u + growthExp t (magnitude M)
  | .three A B C => resultExp t u v (magnitude A) (magnitude B) (magnitude C)

theorem Mode.outCap (op : Mode R) (hR : 1 < R) (hn : R^d ≤ N^t)
    (hx : X ≤ N^u) (hy : Y ≤ N^v) : op.limit d X Y ≤ N^op.outExp t u v := by
  cases op with
  | one M =>
    rw [Mode.limit,Mode.outExp,Nat.pow_add]
    exact Nat.mul_le_mul hx (growth_le hR hn _)
  | three A B C => exact output_le hR hn hx hy

theorem Spec.slabCap {xs : Fin F → Vec a d} {ys : Fin F → Vec b d}
    (T : Spec a b c R) (hR : 1 < R) (hn : R^d ≤ N^t)
    (hx : SlabCap xs (N^u)) (hy : SlabCap ys (N^v)) :
    SlabCap (fun i => T.value (xs i) (ys i)) (N^T.mode.outExp t u v) :=
  fun i j => (T.value_bound (hx i) (hy i) j).trans (T.mode.outCap hR hn le_rfl le_rfl)

end Word3.Stream
