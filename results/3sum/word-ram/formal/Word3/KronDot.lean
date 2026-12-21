import Word3.KronSetup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Literal row evaluation. The bound is on the sum of absolute magnitudes,
    so every intermediate signed sum fits even when the final value cancels. -/

namespace Word3.Kron

open Word3.Ram

variable {I m n : Store} {s w r R H V a : ℕ} {M : Mat R} {i j : Fin R}

def DotFrame (m n : Store) : Prop := Fixed 10 16 m n ∧ n 11 = m 11

theorem term_run (hs : Segment s a R) (hsw : s ≤ w) (hcoef : CoeffBound M H)
    (hH : H ≤ w) (hV : V ≤ w) (hc : Capped m a R V) (ha : m 11 = (a : ℤ))
    (hacc : (m 10).natAbs + H*V ≤ w) (i j : Fin R) :
    ∃ n, Run I r s w (term M i j) m n 103 ∧
      n 10 = m 10 + M i j * m (a+j.val) ∧ DotFrame m n := by
  have hw₁ := hs.capacity
  have hw₂ := hs.index j.isLt
  let m₁ := Ram.set m 15 (j.val : ℤ)
  let m₂ := Ram.set m₁ 14 (↑(a+j.val : ℕ))
  let m₃ := Ram.set m₂ 12 (m (a+j.val))
  let m₄ := Ram.set m₃ 13 (M i j)
  let m₅ := Ram.set m₄ 12 (M i j * m (a+j.val))
  let m₆ := Ram.set m₅ 10 (m 10 + M i j * m (a+j.val))
  have hp : (M i j * m (a+j.val)).natAbs ≤ H*V := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hcoef.2 _ _) (hc _ j.isLt)
  have h₁ : Run I r s w (.atom (.const 15 (j.val : ℤ))) m m₁ 16 :=
    run_nat (by omega) (by omega)
  have h₂ : Run I r s w (.atom (.bin 14 .add 11 15)) m₁ m₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m₁, Ram.set, Op.eval, ha]) (by rw [Int.natAbs_natCast]; omega)
  have hl := hs.upper j.val
  have h₃ : Run I r s w (.atom (.load 12 14)) m₂ m₃ 16 :=
    run_load (by omega) (by omega) hw₂ (set_same _ _ _)
      ((set_ne _ _ (by omega : a+j.val ≠ 14)).trans (set_ne _ _ (by omega : a+j.val ≠ 15)))
      ((hc _ j.isLt).trans hV)
  have h₄ : Run I r s w (.atom (.const 13 (M i j))) m₃ m₄ 16 :=
    run_const (by omega) ((hcoef.2 _ _).trans hH)
  have h₅ : Run I r s w (.atom (.bin 12 .mul 13 12)) m₄ m₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m₄, m₃, Ram.set, Op.eval]) (by omega)
  have h₆ : Run I r s w (.atom (.bin 10 .add 10 12)) m₅ m₆ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [m₅, m₄, m₃, m₂, m₁, Ram.set, Op.eval])
      ((Int.natAbs_add_le _ _).trans (by omega))
  have hf (k : ℕ) (hk : k < 10 ∨ k = 11 ∨ 16 ≤ k) : m₆ k = m k := by
    exact (set_ne _ _ (by omega : k ≠ 10)).trans ((set_ne _ _ (by omega : k ≠ 12)).trans
      ((set_ne _ _ (by omega : k ≠ 13)).trans ((set_ne _ _ (by omega : k ≠ 12)).trans
        ((set_ne _ _ (by omega : k ≠ 14)).trans (set_ne _ _ (by omega : k ≠ 15))))))
  exact ⟨m₆, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆ .skip))))),
    set_same _ _ _, (fun k hk => hf k (by omega)), hf _ (by omega)⟩

theorem dot_run (hs : Segment s a R) (hsw : s ≤ w) (hcoef : CoeffBound M H)
    (hH : H ≤ w) (hV : V ≤ w) (hc : Capped m a R V) (ha : m 11 = (a : ℤ))
    (i : Fin R) (js : List (Fin R))
    (hacc : (m 10).natAbs + js.length*(H*V) ≤ w) :
    ∃ n, Run I r s w (dot M i js) m n (104*js.length+1) ∧
      n 10 = m 10 + (js.map fun j => M i j * m (a+j.val)).sum ∧ DotFrame m n := by
  induction js generalizing m with
  | nil => exact ⟨m, .skip, by simp, Fixed.refl _ _ _, rfl⟩
  | cons j js ih =>
    rw [List.length_cons, Nat.succ_mul] at hacc
    obtain ⟨x, h₁, hx, hf, hx₁⟩ := term_run (I := I) (r := r)
      hs hsw hcoef hH hV hc ha (by omega) i j
    have hhigh : ∀ k < R, x (a+k) = m (a+k) := fun k _ => hf.high (hs.upper _)
    have hm : (M i j * m (a+j.val)).natAbs ≤ H*V := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hcoef.2 _ _) (hc _ j.isLt)
    have hb : (x 10).natAbs + js.length*(H*V) ≤ w := by
      rw [hx]
      have := Int.natAbs_add_le (m 10) (M i j * m (a+j.val))
      omega
    obtain ⟨y, h₂, hy, hg, hy₁⟩ := ih (hc.move hhigh) (hx₁.trans ha) hb
    have hr := Run.seq h₁ h₂
    rw [List.length_cons, show 104*(js.length+1)+1 = 103+(104*js.length+1)+1 by omega]
    refine ⟨y, hr, ?_, hf.trans hg, hy₁.trans hx₁⟩
    have he : (fun j : Fin R => M i j * x (a+j.val)) =
        (fun j : Fin R => M i j * m (a+j.val)) := by
      funext k
      rw [hhigh k.val k.isLt]
    rw [hy, hx, he, List.map_cons, List.sum_cons, add_assoc]

theorem full_dot (hs : Segment s a R) (hsw : s ≤ w) (hcoef : CoeffBound M H)
    (hH : H ≤ w) (hV : V ≤ w) (hc : Capped m a R V) (ha : m 11 = (a : ℤ))
    (hacc : R*H*V ≤ w) (i : Fin R) :
    ∃ n, Run I r s w (.seq (.atom (.const 10 0)) (dot M i (List.finRange R))) m n
        (104*R+18) ∧
      n 10 = ∑ j, M i j * m (a+j.val) ∧ (n 10).natAbs ≤ R*H*V ∧
      Fixed 10 16 m n ∧ n 11 = m 11 := by
  have hS := hs.capacity
  let x := Ram.set m 10 0
  have h₀ : Run I r s w (.atom (.const 10 0)) m x 16 := run_const (by omega) (Nat.zero_le _)
  have hf : Fixed 10 16 m x := Fixed.update _ _ (by decide) (by decide)
  have hhigh : ∀ k < R, x (a+k) = m (a+k) := fun _ _ => hf.high (hs.upper _)
  have hx : x 11 = m 11 := set_ne _ _ (by decide)
  obtain ⟨n, hr, hv, hg, h₁⟩ := dot_run (I := I) (r := r) hs hsw hcoef hH hV
    (hc.move hhigh) (hx.trans ha) i (List.finRange R) (by
      rw [show x 10 = 0 from set_same _ _ _, Int.natAbs_zero, zero_add, List.length_finRange,
        ← Nat.mul_assoc]
      exact hacc)
  rw [List.length_finRange] at hr
  have hres : n 10 = ∑ j, M i j * m (a+j.val) := by
    rw [hv, show x 10 = 0 from set_same _ _ _, zero_add, ← List.sum_toFinset _
      (List.nodup_finRange R), List.toFinset_finRange]
    exact Finset.sum_congr rfl fun j _ => by rw [hhigh j.val j.isLt]
  rw [show 104*R+18 = 16+(104*R+1)+1 by omega]
  refine ⟨n, .seq h₀ hr, hres, ?_, hf.trans hg, h₁.trans hx⟩
  rw [hres, Nat.mul_assoc]
  apply (Int.natAbs_sum_le _ _).trans
  have hsum := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin R))
    (fun j => (M i j * m (a+j.val)).natAbs) (H*V) (by
      intro j _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hcoef.2 _ _) (hc _ j.isLt))
  simpa using hsum

end Word3.Kron
