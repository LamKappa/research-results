import Word3.ProbeTypes

/-!
The direct axis. A digit occupies one of two disjoint intervals, the second
possibly shorter. Modular evaluation at any fixed interval origin remains
injective even on unused binary extensions of its last interval.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Finset

variable {p d w n : ℕ}

theorem weightOf_lt (ξ : Binary w) : weightOf ξ < 2^w :=
  (finFunctionFinEquiv (m:=2) (n:=w) ξ).isLt

theorem weightOf_inj : Function.Injective (weightOf (ℓ:=w)) := by
  intro ξ η h
  exact (finFunctionFinEquiv (m:=2) (n:=w)).injective (Fin.ext h)

theorem weightOf_bits (hx : n < 2^w) : weightOf (bitString w n) = n := by
  let e := finFunctionFinEquiv (m:=2) (n:=w)
  let y : Fin (2^w) := ⟨n,hx⟩
  have he : bitString w n = e.symm y := by
    funext i
    apply Fin.ext
    change ((n / 2^i.val : ℕ) : ZMod 2).val = (n / 2^i.val) % 2
    rw [ZMod.val_natCast]
  rw [he]
  exact congrArg Fin.val (e.apply_symm_apply y)

theorem blocks_inj {ξ η : Name p d} (h : ∀ i, blockBits p ξ i = blockBits p η i) : ξ = η := by
  funext a
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m:=d) (n:=Nat.log 2 p)).surjective a
  exact congrFun (h i) j

theorem digitRaw_inj [NeZero p] : Function.Injective (digitRaw p (d:=d)) := by
  intro ξ η h
  apply blocks_inj
  intro i
  apply weightOf_inj
  have hh := congrArg ZMod.val (congrFun h i)
  unfold digitRaw at hh
  rwa [ZMod.val_natCast_of_lt ((weightOf_lt _).trans_le (Nat.pow_log_le_self _ (NeZero.ne p))),
    ZMod.val_natCast_of_lt ((weightOf_lt _).trans_le (Nat.pow_log_le_self _ (NeZero.ne p)))] at hh

theorem dig_inj [NeZero p] (τ : Origin d) : Function.Injective (dig p τ) :=
  fun _ _ h => digitRaw_inj (add_left_cancel h)

theorem dig_nat (τ : Origin d) (ξ : Name p d) (i : Fin d) :
    dig p τ ξ i = ((originAt p (τ i) + weightOf (blockBits p ξ i) : ℕ) : ZMod p) := by
  rw [Nat.cast_add]
  rfl

theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide +kernel

variable [NeZero p]

private theorem interval (z : Direct p d) (i : Fin d) :
    originAt p (origin z i) ≤ (z i).val ∧
    (z i).val - originAt p (origin z i) < 2 ^ Nat.log 2 p := by
  have h1 := ZMod.val_lt (z i)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [pow_succ] at h2
  unfold origin originAt
  split
  · rename_i h
    simp [h]
  · rename_i h
    rw [ZMod.val_one,one_mul]
    omega

omit [NeZero p] in
theorem block_name (z : Direct p d) (i : Fin d) :
    blockBits p (nameOf z) i =
      bitString (Nat.log 2 p) ((z i).val - originAt p (origin z i)) := by
  funext j
  simp only [blockBits,nameOf,Equiv.symm_apply_apply]

theorem valid_name (z : Direct p d) : Valid p (origin z) (nameOf z) := by
  intro i
  rw [block_name, weightOf_bits (interval z i).2,Nat.add_sub_of_le (interval z i).1]
  exact ZMod.val_lt _

theorem dig_name (z : Direct p d) : dig p (origin z) (nameOf z) = z := by
  funext i
  rw [dig_nat,block_name,weightOf_bits (interval z i).2,Nat.add_sub_of_le (interval z i).1,
    ZMod.natCast_zmod_val]

omit [NeZero p] in
theorem origin_dig {τ : Origin d} {ξ : Name p d} (h : Valid p τ ξ) :
    origin (dig p τ ξ) = τ := by
  funext i
  have hh := weightOf_lt (blockBits p ξ i)
  rw [origin,dig_nat,ZMod.val_natCast_of_lt (h i)]
  rcases bit_cases (τ i) with hi|hi
  · simp [originAt,hi,hh]
  · simp [originAt,hi,show (1 : ZMod 2).val = 1 by rfl]

theorem nameOf_dig {τ : Origin d} {ξ : Name p d} (h : Valid p τ ξ) :
    nameOf (dig p τ ξ) = ξ := by
  have he := dig_name (dig p τ ξ)
  rw [origin_dig h] at he
  exact dig_inj τ he

theorem unique_name (z : Direct p d) :
    ∃! u : Origin d × Name p d, Valid p u.1 u.2 ∧ dig p u.1 u.2 = z := by
  refine ⟨(origin z,nameOf z),⟨valid_name z,dig_name z⟩,?_⟩
  rintro ⟨τ,ξ⟩ ⟨h,rfl⟩
  exact Prod.ext (origin_dig h).symm (nameOf_dig h).symm

end Word3.Probe
