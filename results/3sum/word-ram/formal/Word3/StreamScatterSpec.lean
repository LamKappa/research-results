import Word3.StreamFine
import Word3.BucketBuild

/-!
Record-to-slab interface. Record addresses are relative to the dense
workspace base, measured in words, not in bytes. Equal addresses denote
signed additions. A key not appearing in any record has value zero.
-/

set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w B count : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X]

def leftAddr (L : Coding p m k i j a b c o)
    (h : flat k v → Dims.Head p (25*m)) (l : flat k v → Dims.Leaf p (25*m))
    (d : flat k v → Dims.Band p (25*m)) (s : Tail p e) :=
  (slots p m k v i j a b c o e).left +
    (Numbering.vectors L.srcA v (Blocks.perm.symm
      (Reorder.change (permute v k) h, Reorder.change (permute v k) l,
        Reorder.change (permute v k) d))).val * p^e + (Numbering.labels p e s).val

def rightAddr (L : Coding p m k i j a b c o)
    (l : flat k v → Dims.Full p (25*m)) (d : flat k v → Dims.Band p (25*m))
    (q : flat k v → FKey p m) (s : Tail p e) :=
  (slots p m k v i j a b c o e).right +
    (Numbering.vectors L.srcB v (Blocks.perm.symm
      (Reorder.change (permute v k) l, Reorder.change (permute v k) d,
        Reorder.change (permute v k) q))).val * p^e + (Numbering.labels p e s).val

structure Covers (L : Coding p m k i j a b c o)
    (x : In1 p m k v (Tail p e)) (y : In2 p m k v X (Tail p e))
    (F : X → flat k v → FKey p m) (count : ℕ) (code : ℕ → ℕ) (val : ℕ → ℤ) : Prop where
  left : ∀ h l d s, Trie.Batch.amount count code val 0 (leftAddr L h l d s) = x h l d s
  right : ∀ l d q s, Trie.Batch.amount count code val 0 (rightAddr L l d q s) =
    ∑ t, if F t = q then y l t d s else 0

structure Tape (p m k v i j a b c o e count : ℕ) (code : ℕ → ℕ)
    (val : ℕ → ℤ) (mem : Store) : Prop where
  depth : mem 0 = (v : ℤ)
  tail : mem 1 = (e : ℤ)
  start : mem 2 = (volume p m k v i j a b c o e : ℤ)
  number : mem 3 = (count : ℤ)
  items : Trie.Batch.Installed mem (volume p m k v i j a b c o e) count code val
  bounds : ∀ l < count, 97 ≤ code l ∧ code l < volume p m k v i j a b c o e

theorem leftAddr_bounds (L : Coding p m k i j a b c o)
    (h : flat k v → Dims.Head p (25*m)) (l : flat k v → Dims.Leaf p (25*m))
    (d : flat k v → Dims.Band p (25*m)) (s : Tail p e) :
    97 ≤ leftAddr L h l d s ∧ leftAddr L h l d s < volume p m k v i j a b c o e := by
  let P := slots p m k v i j a b c o e
  have h₀ : 97 ≤ P.left := Nat.le_add_right _ _
  have hr : P.left+i^v*p^e ≤ P.right := le_rfl
  have hroom : Room (volume p m k v i j a b c o e) i j a b c o (Rad p (25*m) k) v p
      (width p) e P := packedPorts_ok _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨_,_,_,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hroom
  let k₀ := Numbering.vectors L.srcA v (Blocks.perm.symm
      (Reorder.change (permute v k) h, Reorder.change (permute v k) l,
        Reorder.change (permute v k) d))
  have := Kron.block_lt k₀.isLt (Numbering.labels p e s).isLt
  change 97 ≤ P.left + k₀.val * p^e + (Numbering.labels p e s).val ∧
    P.left + k₀.val * p^e + (Numbering.labels p e s).val < _
  omega

theorem rightAddr_bounds (L : Coding p m k i j a b c o)
    (l : flat k v → Dims.Full p (25*m)) (d : flat k v → Dims.Band p (25*m))
    (q : flat k v → FKey p m) (s : Tail p e) :
    97 ≤ rightAddr L l d q s ∧ rightAddr L l d q s < volume p m k v i j a b c o e := by
  let P := slots p m k v i j a b c o e
  have h₀ : 97 ≤ P.left := Nat.le_add_right _ _
  have hroom : Room (volume p m k v i j a b c o e) i j a b c o (Rad p (25*m) k) v p
      (width p) e P := packedPorts_ok _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨_,_,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := hroom
  let k₀ := Numbering.vectors L.srcB v (Blocks.perm.symm
      (Reorder.change (permute v k) l, Reorder.change (permute v k) d,
        Reorder.change (permute v k) q))
  have := Kron.block_lt k₀.isLt (Numbering.labels p e s).isLt
  change 97 ≤ P.right + k₀.val * p^e + (Numbering.labels p e s).val ∧
    P.right + k₀.val * p^e + (Numbering.labels p e s).val < _
  omega

end Word3.Stream.Rates
