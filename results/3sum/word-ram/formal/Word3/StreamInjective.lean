import Word3.StreamScatterSpec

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

omit [Fact p.Prime] in
theorem pair_address_eq {A B : Type} {l t : ℕ} (E : A ≃ Fin l) (F : B ≃ Fin t)
    (s : ℕ) (x x' : A) (y y' : B) :
    s+(E x).val*t+(F y).val = s+(E x').val*t+(F y').val ↔ x = x' ∧ y = y' := by
  rw [Nat.add_assoc,Nat.add_assoc s, Nat.add_left_cancel_iff]
  constructor
  · intro h
    obtain ⟨he,hf⟩ := Kron.block_inj (F y).isLt (F y').isLt h
    exact ⟨E.injective (Fin.ext he), F.injective (Fin.ext hf)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem leftAddr_eq (L : Coding p m k i j a b c o)
    (h h' : flat k v → Dims.Head p (25*m)) (l l' : flat k v → Dims.Leaf p (25*m))
    (d d' : flat k v → Dims.Band p (25*m)) (s s' : Tail p e) :
    leftAddr L h l d s = leftAddr L h' l' d' s' ↔
      h = h' ∧ l = l' ∧ d = d' ∧ s = s' := by
  rw [leftAddr,leftAddr,pair_address_eq]
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_assoc]

theorem rightAddr_eq (L : Coding p m k i j a b c o)
    (l l' : flat k v → Dims.Full p (25*m)) (d d' : flat k v → Dims.Band p (25*m))
    (q q' : flat k v → FKey p m) (s s' : Tail p e) :
    rightAddr L l d q s = rightAddr L l' d' q' s' ↔
      l = l' ∧ d = d' ∧ q = q' ∧ s = s' := by
  rw [rightAddr,rightAddr,pair_address_eq]
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_assoc]

theorem leftAddr_lt_rightAddr (L : Coding p m k i j a b c o)
    (h : flat k v → Dims.Head p (25*m)) (l : flat k v → Dims.Leaf p (25*m))
    (d : flat k v → Dims.Band p (25*m)) (s : Tail p e)
    (l' : flat k v → Dims.Full p (25*m)) (d' : flat k v → Dims.Band p (25*m))
    (q' : flat k v → FKey p m) (s' : Tail p e) :
    leftAddr L h l d s < rightAddr L l' d' q' s' := by
  let key := Numbering.vectors L.srcA v (Blocks.perm.symm
    (Reorder.change (permute v k) h, Reorder.change (permute v k) l,
      Reorder.change (permute v k) d))
  let P := slots p m k v i j a b c o e
  have h₀ : P.left+i^v*p^e = P.right := rfl
  have h₁ := Kron.block_lt key.isLt (Numbering.labels p e s).isLt
  have h₂ : leftAddr L h l d s < P.right := by
    change P.left + key.val*p^e+(Numbering.labels p e s).val < P.right
    omega
  exact h₂.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem leftAddr_ne_rightAddr (L : Coding p m k i j a b c o)
    (h : flat k v → Dims.Head p (25*m)) (l : flat k v → Dims.Leaf p (25*m))
    (d : flat k v → Dims.Band p (25*m)) (s : Tail p e)
    (l' : flat k v → Dims.Full p (25*m)) (d' : flat k v → Dims.Band p (25*m))
    (q' : flat k v → FKey p m) (s' : Tail p e) :
    leftAddr L h l d s ≠ rightAddr L l' d' q' s' :=
  (leftAddr_lt_rightAddr L h l d s l' d' q' s').ne

end Word3.Stream.Rates
