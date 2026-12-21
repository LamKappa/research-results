import Word3.QuickPower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
namespace Word3.Ram
open Counter
variable {X : Type} {C : Context X} {N : X → ℕ}
    {f : (x : X) → Fin (N x) → ℕ}

def rest (f : (x : X) → Fin (N x) → ℕ) (x : X) (i : ℕ) :=
  ∑ j, if i ≤ j.val then f x j else 0

theorem rest_step (f : (x : X) → Fin (N x) → ℕ) (x : X) (i : Fin (N x)) :
    rest f x i.val = rest f x (i.val+1) + f x i := by
  let pulse := fun j => if j=i then f x i else 0
  have he : ∑ j, pulse j = f x i := by simp [pulse]
  calc
    _ = ∑ j : Fin (N x), ((if i.val+1 ≤ j.val then f x j else 0) + pulse j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : j=i
      · simp [e,pulse]
      · have h : j.val ≠ i.val := fun q => e (Fin.ext q)
        simp [pulse,e,show (i.val ≤ j.val) ↔ (i.val+1 ≤ j.val) by omega]
    _ = _ := by rw [Finset.sum_add_distrib,he];rfl

theorem rest_max (h : ReadEach C N f) (len : NatFast C N) :
    Held C.n N (fun x i => (rest f x i:ℤ)) := by
  obtain ⟨k,hk⟩ := h.word len
  obtain ⟨a,ha⟩ := len.word
  apply Counter.Held.of_nat (a+k)
  intro x i _
  have hg (j : Fin (N x)) (_ : j ∈ Finset.univ) :
      (if i ≤ j.val then f x j else 0) ≤ (C.n x+2)^k := by
    split
    · exact hk _ _
    · omega
  have hh := Finset.sum_le_card_nsmul _ _ _ hg
  rw [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact hh.trans (times_bound (ha _) le_rfl)

theorem NatFast.sum (len : NatFast C N) (ht : Tiny C.n N) (h : ReadEach C N f) :
    NatFast C (fun x => ∑ j, f x j) := by
  let V := fun x i => (rest f x i:ℤ)
  have hb := rest_max h len
  have z : NatFast C (fun x => rest f x 0) := by
    apply NatFast.fold (U:=rest f) len ht hb
    · apply (NatFast.const C 0).change
      intro x
      symm
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.not_le.mpr j.isLt)
    · intro a ha
      have ac : NatFast (env C N V a ha) (fun y => rest f y.1 (y.2.val+1)) :=
        acc hb a ha
      have b := h (down C N V a ha) Sigma.snd (index len.word V a ha)
      exact (ac.add b).change (fun y => (rest_step f y.1 y.2).symm)
  simpa [rest] using z

theorem NatFast.pack {b : ℕ} (hb : 0 < b) (len : NatFast C N)
    (ht : Tiny C.n N) (size : Bound C.n fun x => b^N x)
    (digits : (x : X) → Fin (N x) → Fin b)
    (h : ReadEach C N (fun x i => (digits x i).val)) :
    NatFast C (fun x => (finFunctionFinEquiv (digits x)).val) := by
  change NatFast C (fun x => ∑ i, (digits x i).val * b^i.val)
  apply NatFast.sum len ht
  intro Y E π embed j hj
  exact (h embed j hj).mul ((NatFast.const E b).pow_below hj (embed.tiny ht)
    (embed.bound size) (fun _ => hb) (fun y => (j y).isLt.le))

end Word3.Ram
