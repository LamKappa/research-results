import BOne.WeightedSupport
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Field.ZMod

/-! Actual full flags for B1. The entry layer is transported by an
invertible linear map, chosen once on the fixed block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Flag
open Shell Finset
variable {J : ℕ} {V : Type} [AddCommGroup V]

def stop (x : Fin J → V) : ℕ :=
  univ.sup fun k => if x k = 0 then 0 else k.val+1

theorem stop_iff (x : Fin J → V) (i : ℕ) :
    stop x ≤ i ↔ ∀ k, i ≤ k.val → x k = 0 := by
  rw [stop,Finset.sup_le_iff]
  constructor
  · intro h k hk
    by_contra h0
    have he := h k (mem_univ _)
    rw [ite_eq_right h0] at he
    omega
  · intro h k _
    split
    · omega
    · rename_i h0
      exact Nat.lt_of_not_ge (fun hk => h0 (h k hk))

theorem stop_zero (x : Fin J → V) : stop x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero,stop_iff]
  exact ⟨fun h => funext fun i => h i (Nat.zero_le _),fun h i _ => by rw [h];rfl⟩

def position (x : Fin J → V) : Level J :=
  ⟨stop x, Nat.lt_succ_of_le ((stop_iff x J).mpr fun k hk => (Nat.not_le.mpr k.isLt hk).elim)⟩

/-- The value at a layer is a linear suffix. An arbitrary layer choice
thus has exactly the advertised number of possible coset addresses. -/
def tail (i : Level J) (x : Fin J → V) : Fin (gap i) → V :=
  fun k => x ⟨i.val+k.val, by have := k.isLt; unfold gap at *;omega⟩

theorem suffix {i : Level J} {x y : Fin J → V} :
    tail i x = tail i y ↔ position (x-y) ≤ i := by
  change _ ↔ stop (x-y) ≤ i.val
  rw [stop_iff]
  constructor
  · intro h k hk
    let l : Fin (gap i) := ⟨k.val-i.val,by unfold gap;omega⟩
    have he := congrFun h l
    have ei : (⟨i.val+l.val,by have := l.isLt;unfold gap at *;omega⟩ : Fin J) = k := by
      ext;dsimp [l];omega
    unfold tail at he
    rw [ei] at he
    simpa only [Pi.sub_apply,sub_eq_zero] using he
  · intro h
    funext k
    simp only [Pi.sub_apply,sub_eq_zero] at h
    exact h _ (Nat.le_add_right _ _)

theorem neg_position (x : Fin J → V) : position (-x) = position x := by
  ext
  change stop (-x) = stop x
  apply Nat.le_antisymm
  · rw [stop_iff]
    intro k hk
    have he := (stop_iff x _).mp le_rfl k hk
    simp [he]
  · rw [stop_iff]
    intro k hk
    have he := (stop_iff (-x) _).mp le_rfl k hk
    simpa using he

variable (V) [Fintype V]

theorem layer_count (i : Level J) :
    Fintype.card {x : Fin J → V // position x = i} ≤ (Fintype.card V)^i.val := by
  let f : {x : Fin J → V // position x = i} → Fin i.val → V :=
    fun v k => v.val ⟨k.val,by omega⟩
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext k
    by_cases hk : k.val < i.val
    · exact congrFun h ⟨k.val,hk⟩
    · have bound (v : {x : Fin J → V // position x = i}) : v.val k = 0 := by
        have hv : stop v.val = i.val := congrArg Fin.val v.property
        exact (stop_iff v.val i.val).mp hv.le _ (Nat.le_of_not_lt hk)
      exact (bound x).trans (bound y).symm
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem total_mass :
    ∑ x : Fin J → V, Fintype.card V ^ mass (position x) ≤
      (J+1) * Fintype.card (Fin J → V) := by
  let q := Fintype.card V
  have hq : 0 < q := Fintype.card_pos
  calc
    _ = ∑ x : Fin J → V, ∑ i : Level J,
        if position x = i then q^mass i else 0 := by simp [q]
    _ = ∑ i : Level J, ∑ x : Fin J → V,
        if position x = i then q^mass i else 0 := sum_comm
    _ ≤ ∑ _ : Level J, q^J := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul]
      have h : (univ.filter fun x : Fin J → V => position x = i).card ≤ q^i.val := by
        rw [← Fintype.card_subtype]
        exact layer_count V i
      apply (Nat.mul_le_mul_right _ h).trans
      rw [←pow_add]
      apply Nat.pow_le_pow_right hq
      unfold mass gap
      split <;> omega
    _ = _ := by simp [q,Level]

end BOne.Flag
