import Word3.Offers
import Word3.ZeroBounds

/-! The bound deliberately allows every summation in a signal. No
cancellation or sparsity of the auxiliary tensor is required. -/
set_option autoImplicit false
noncomputable section
namespace Word3.Offers
open Outer
open scoped Classical
variable {H A B C D X Y S : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype D]
  [Fintype Y] [DecidableEq Y] [AddCommGroup S] [AddCommGroup D] [AddCommGroup Y]
  {n k w : ℕ}

theorem total_bound {A : Type} [Fintype A] (h : Fintype.card A ≤ n) {f : A → ℤ}
    (hv : ∀ i, (f i).natAbs ≤ n^k) :
    (∑ i, f i).natAbs ≤ n^(k+1) := by
  apply (Word3.Zero.sum_bound (fun i _ => hv i)).trans
  rw [Finset.card_univ,pow_succ']
  exact Nat.mul_le_mul_right _ h

theorem signal_bound (P : Relation H C A B S D) (x : Lhs H A D Y)
    (y : Rhs B X D Y) (p : X → S)
    (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
    (hd : Fintype.card D ≤ n) (hy : Fintype.card Y ≤ n) (hx : Fintype.card X ≤ n)
    (l : ∀ h a b t, (x h a b t).natAbs ≤ n^(w+1))
    (r : ∀ a i b t, (y a i b t).natAbs ≤ n^(w+1))
    (h : H) (o : C) (s : S) (z : Y) :
    (batch P x y p h o s z).natAbs ≤ n^(2*w+9) := by
  unfold batch component line tailSum
  rw [show 2*w+9=(w+1+(w+1))+1+1+1+1+1+1+1 by omega]
  apply total_bound hx;intro i
  apply total_bound ha;intro a
  apply total_bound hb;intro b
  apply total_bound hd;intro d
  apply total_bound hd;intro e
  split
  · apply total_bound hy;intro t
    apply total_bound hy;intro u
    split
    · rw [Int.natAbs_mul,pow_add]
      exact Nat.mul_le_mul (l _ _ _ _) (r _ _ _ _)
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end Word3.Offers
