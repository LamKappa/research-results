import Word3.StreamKeys
import Word3.StreamPlaced

/-!
Logical record keys and their numeric addresses. Nothing here assumes
injectivity of the right shift map. Multiple keys with the same shift
sum in a single slot, including signed cancellations.
-/

set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w B count W : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X]

abbrev UnshiftedKey (p m k v e : ℕ) (X : Type) :=
  (flat k v → Dims.Full p (25*m)) × X × (flat k v → Dims.Band p (25*m)) × Tail p e

abbrev Record (p m k v e : ℕ) (X : Type) := LeftKey p m k v e ⊕ UnshiftedKey p m k v e X

def recordAddr (L : Coding p m k i j a b c o) (F : X → flat k v → FKey p m) :
    Record p m k v e X → ℕ
  | .inl (h,l,d,s) => leftAddr L h l d s
  | .inr (l,t,d,s) => rightAddr L l d (F t) s

omit [Fintype X] in
theorem recordAddr_bounds (L : Coding p m k i j a b c o) (F : X → flat k v → FKey p m)
    (x : Record p m k v e X) :
    97 ≤ recordAddr L F x ∧ recordAddr L F x < volume p m k v i j a b c o e := by
  rcases x with ⟨h,l,d,s⟩ | ⟨l,t,d,s⟩
  · exact leftAddr_bounds _ _ _ _ _
  · exact rightAddr_bounds _ _ _ _ _

variable [DecidableEq X]

def leftOf (rows : Fin count → Record p m k v e X) (weight : ℕ → ℤ) :
    In1 p m k v (Tail p e) :=
  fun h l d s => ∑ z, if rows z = .inl (h,l,d,s) then weight z.val else 0

def rightOf (rows : Fin count → Record p m k v e X) (weight : ℕ → ℤ) :
    In2 p m k v X (Tail p e) :=
  fun l t d s => ∑ z, if rows z = .inr (l,t,d,s) then weight z.val else 0

theorem records_cover (L : Coding p m k i j a b c o) (F : X → flat k v → FKey p m)
    (rows : Fin count → Record p m k v e X) (weight : ℕ → ℤ)
    (code : ℕ → ℕ) (hcode : ∀ z : Fin count, code z.val = recordAddr L F (rows z)) :
    Covers L (leftOf rows weight) (rightOf rows weight) F count code weight := by
  constructor
  · intro h l d s
    apply Finset.sum_congr rfl
    intro z _
    rw [hcode z]
    cases hr : rows z with
    | inl data =>
      obtain ⟨u,r,b,t⟩ := data
      simp [recordAddr,leftAddr_eq]
    | inr data =>
      obtain ⟨r,q,b,t⟩ := data
      have hne := (leftAddr_lt_rightAddr L h l d s r b (F q) t).ne'
      simp [recordAddr,hne]
  · intro l d q s
    unfold rightOf
    simp_rw [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [hcode z]
    cases hr : rows z with
    | inl data =>
      obtain ⟨h,r,b,t⟩ := data
      have hne := (leftAddr_lt_rightAddr L h r b t l d q s).ne
      simp [recordAddr,hne]
    | inr data =>
      obtain ⟨r,y,b,t⟩ := data
      rw [Finset.sum_eq_single y]
      · simp only [recordAddr,Nat.zero_le, true_and,rightAddr_eq,Sum.inr.injEq,Prod.mk.injEq]
        split_ifs <;> simp_all
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

omit [Fintype X] [Fact p.Prime] in
theorem record_bound (rows : Fin count → Record p m k v e X) (weight : ℕ → ℤ)
    (hweight : ∀ k < count, (weight k).natAbs ≤ W) :
    (∀ h l d s, (leftOf rows weight h l d s).natAbs ≤ count*W) ∧
    (∀ l t d s, (rightOf rows weight l t d s).natAbs ≤ count*W) := by
  have aux (x : Record p m k v e X) :
      (∑ i, if rows i = x then weight i.val else 0).natAbs ≤ count*W := by
    have h := Zero.sum_bound (s := Finset.univ) (f := fun i =>
      if rows i = x then weight i.val else 0) (C := W) (by
        intro i _
        split
        · exact hweight _ i.isLt
        · exact Nat.zero_le _)
    simpa using h
  exact ⟨fun _ _ _ _ => aux _,fun _ _ _ _ => aux _⟩

end Word3.Stream.Rates
