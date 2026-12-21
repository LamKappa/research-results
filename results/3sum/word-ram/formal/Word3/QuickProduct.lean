import Word3.SeriesSum
import Word3.ZeroBounds

/-! The product of logarithmically many fixed-alphabet terms. -/
set_option autoImplicit false
namespace Word3.Ram
open Counter
variable {X : Type} {C : Context X} {N : X → ℕ}
    {f : (x : X) → Fin (N x) → ℕ}

def restProduct (f : (x : X) → Fin (N x) → ℕ) (x : X) (i : ℕ) :=
  ∏ j, if i ≤ j.val then f x j else 1

theorem restProduct_step (f : (x : X) → Fin (N x) → ℕ) (x : X) (i : Fin (N x)) :
    restProduct f x i.val = restProduct f x (i.val+1) * f x i := by
  let pulse := fun j => if j=i then f x i else 1
  have he : ∏ j, pulse j = f x i := by simp [pulse]
  calc
    _ = ∏ j : Fin (N x), ((if i.val+1 ≤ j.val then f x j else 1) * pulse j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases e : j=i
      · simp [e,pulse]
      · have h : j.val ≠ i.val := fun q => e (Fin.ext q)
        simp [pulse,e,show (i.val ≤ j.val) ↔ (i.val+1 ≤ j.val) by omega]
    _ = _ := by rw [Finset.prod_mul_distrib,he];rfl


theorem NatFast.product {D : ℕ} (len : Width C N) (hD : 1 ≤ D)
    (hm : ∀ x i, f x i ≤ D) (h : ReadEach C N f) :
    NatFast C (fun x => ∏ j, f x j) := by
  let U := restProduct f
  let V := fun x i => (U x i:ℤ)
  have hb : Held C.n N V := by
    obtain ⟨k,hk⟩ := len.short.pow D
    apply Held.of_nat k
    intro x i _
    apply le_trans _ (hk x)
    have p : (∏ j, if i ≤ j.val then f x j else 1) ≤ (∏ _ : Fin (N x), D) := by
      apply Finset.prod_le_prod
      intro j _
      split
      · exact hm _ _
      · exact hD
    simpa [U,restProduct] using p
  have z : NatFast C (fun x => U x 0) := by
    apply NatFast.fold (U:=U) len.read len.short.tiny hb
    · apply (NatFast.const C 1).change
      intro x
      symm
      exact Finset.prod_eq_one fun j _ => ite_eq_right (Nat.not_le.mpr j.isLt)
    · intro a ha
      have ac : NatFast (env C N V a ha) (fun y => U y.1 (y.2.val+1)) := acc hb a ha
      have b := h (down C N V a ha) Sigma.snd (index len.read.word V a ha)
      exact (ac.mul b).change (fun y => (restProduct_step f y.1 y.2).symm)
  simpa [U,restProduct] using z

end Word3.Ram
