import Word3.ResolveFold
import Word3.QuickProduct

/-! Products over variable length with a fixed finite alphabet of
signed coefficients. The intermediate accumulator is a short integer. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace BOne.Arrays
open Word3 Word3.Ram Word3.Ram.Counter Finset
variable {X A : Type} {C : Context X} {N : X → ℕ}
    {v : X → A} {f : (x : X) → Fin (N x) → ℤ}

theorem signed (h : Static C v) (g : A → ℤ) : Ram.Fast C (fun x => g (v x)) :=
  (Ram.Fast.sub (h fun a => (g a).toNat) (h fun a => (-g a).toNat)).change
    fun x => by dsimp only;omega

theorem fixedSum {F : X → A → ℤ} (h : ∀ a, Ram.Fast C (fun x => F x a))
    (s : Finset A) : Ram.Fast C (fun x => ∑ a ∈ s, F x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ram.Fast.const C 0
  | @insert a s ha ih => simpa only [sum_insert ha] using (h a).add ih

def factors (f : (x : X) → Fin (N x) → ℤ) (x : X) (i : ℕ) :=
  ∏ j, if i ≤ j.val then f x j else 1

theorem factors_step (f : (x : X) → Fin (N x) → ℤ) (x : X) (i : Fin (N x)) :
    factors f x i.val = factors f x (i.val+1) * f x i := by
  let pulse := fun j => if j=i then f x i else 1
  have he : ∏ j, pulse j = f x i := by simp [pulse]
  calc
    _ = ∏ j : Fin (N x), ((if i.val+1 ≤ j.val then f x j else 1) * pulse j) := by
      apply prod_congr rfl
      intro j _
      by_cases e : j=i
      · simp [e,pulse]
      · have h : j.val ≠ i.val := fun q => e (Fin.ext q)
        simp [pulse,e,show (i.val ≤ j.val) ↔ (i.val+1 ≤ j.val) by omega]
    _ = _ := by rw [prod_mul_distrib,he];rfl

theorem product {D : ℕ} (len : Width C N) (hD : 1 ≤ D)
    (hm : ∀ x i, (f x i).natAbs ≤ D) (h : Fill.Local C N f) :
    Ram.Fast C (fun x => ∏ j, f x j) := by
  have hb : Held C.n N (factors f) := by
    obtain ⟨k,hk⟩ := len.short.pow D
    refine ⟨k,fun x i _ => ?_⟩
    unfold factors
    apply (Zero.prod_bound (C:=D) (by
      intro j _
      split
      · exact hm _ _
      · exact hD)).trans
    simpa using hk x
  have t : Ram.Fast C (fun x => factors f x 0) := by
    apply Ram.Fast.fold len.read len.short.tiny hb
    · apply (Ram.Fast.const C 1).change
      intro x
      symm
      exact prod_eq_one fun j _ => ite_eq_right (Nat.not_le.mpr j.isLt)
    · intro a ha
      have b := h (down C N (factors f) a ha) Sigma.snd (index len.read.word (factors f) a ha)
      exact ((acc hb a ha).mul b).change (fun y => (factors_step f y.1 y.2).symm)
  simpa [factors] using t

theorem product_map [Fintype A] {u : (x : X) → Fin (N x) → A}
    (len : Width C N) (a : Series C u) (g : A → ℤ) :
    Ram.Fast C (fun x => ∏ j, g (u x j)) := by
  let d := univ.sup (fun z => (g z).natAbs)
  refine product (D:=d+1) (f:=fun x i => g (u x i)) len (Nat.succ_pos _) ?_ ?_
  · exact fun _ _ => (le_sup (f:=fun z => (g z).natAbs) (mem_univ _)).trans (Nat.le_succ _)
  · exact fun e j hj => signed (a.get e j hj) g

end BOne.Arrays
