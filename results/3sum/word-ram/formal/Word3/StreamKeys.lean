import Word3.StreamInjective

/-! The two logical address spaces after the right shift has been applied. -/
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option autoImplicit false
namespace Word3.Stream.Rates
open Word3.ReadTable
variable {p m k v i j a b c o e : ℕ} [Fact p.Prime]
abbrev LeftKey (p m k v e : ℕ) :=
  (flat k v → Dims.Head p (25*m)) × (flat k v → Dims.Leaf p (25*m)) ×
    (flat k v → Dims.Band p (25*m)) × Tail p e

abbrev RightKey (p m k v e : ℕ) :=
  (flat k v → Dims.Full p (25*m)) × (flat k v → Dims.Band p (25*m)) ×
    (flat k v → FKey p m) × Tail p e

def leftSlot (L : Coding p m k i j a b c o) (x : LeftKey p m k v e) :=
  leftAddr L x.1 x.2.1 x.2.2.1 x.2.2.2

def rightSlot (L : Coding p m k i j a b c o) (y : RightKey p m k v e) :=
  rightAddr L y.1 y.2.1 y.2.2.1 y.2.2.2

theorem leftSlot_eq (L : Coding p m k i j a b c o) (x y : LeftKey p m k v e) :
    leftSlot L x = leftSlot L y ↔ x = y := by
  obtain ⟨h,l,d,s⟩ := x
  obtain ⟨h',l',d',s'⟩ := y
  simp only [leftSlot,leftAddr_eq,Prod.mk.injEq]

theorem rightSlot_eq (L : Coding p m k i j a b c o) (x y : RightKey p m k v e) :
    rightSlot L x = rightSlot L y ↔ x = y := by
  obtain ⟨l,d,q,s⟩ := x
  obtain ⟨l',d',q',s'⟩ := y
  simp only [rightSlot,rightAddr_eq,Prod.mk.injEq]

theorem leftSlot_ne_rightSlot (L : Coding p m k i j a b c o)
    (x : LeftKey p m k v e) (y : RightKey p m k v e) : leftSlot L x ≠ rightSlot L y :=
  leftAddr_ne_rightAddr _ _ _ _ _ _ _ _ _

abbrev LeftRows (p m k v e : ℕ) := List (LeftKey p m k v e × ℤ)
abbrev RightRows (p m k v e : ℕ) := List (RightKey p m k v e × ℤ)

section listSum

variable {A K : Type} [DecidableEq K]

def keySum (xs : List (K × ℤ)) (z : K) :=
  (xs.map fun x => if x.1 = z then x.2 else 0).sum

theorem keySum_fin (xs : List (K × ℤ)) (z : K) :
    keySum xs z = ∑ r : Fin xs.length, if xs[r.val].1 = z then xs[r.val].2 else 0 := by
  let g := fun x : K × ℤ => if x.1 = z then x.2 else 0
  have hh : xs.map g = List.ofFn (fun r : Fin xs.length => g xs[r.val]) := by
    apply List.ext_getElem <;> simp
  change (xs.map g).sum = _
  rw [hh,List.sum_ofFn]

theorem keySum_map (xs : List A) (key : A → K) (weight : A → ℤ) (z : K) :
    keySum (xs.map fun x => (key x,weight x)) z =
      (xs.map fun x => if key x = z then weight x else 0).sum := by
  simp only [keySum,List.map_map,Function.comp_def]

theorem keySum_ofFn (n : ℕ) (key : Fin n → K) (weight : Fin n → ℤ) (z : K) :
    keySum (List.ofFn fun i => (key i,weight i)) z =
      ∑ i, if key i = z then weight i else 0 := by
  simp only [keySum,List.map_ofFn,Function.comp_def,List.sum_ofFn]

theorem keySum_finset [DecidableEq A] (s : Finset A) (xs : List A)
    (hn : xs.Nodup) (hs : xs.toFinset = s) (key : A → K) (weight : A → ℤ) (z : K) :
    keySum (xs.map fun i => (key i,weight i)) z =
      ∑ i ∈ s, if key i = z then weight i else 0 := by
  rw [keySum_map,← List.sum_toFinset _ hn,hs]

theorem keySum_toList [DecidableEq A] (s : Finset A)
    (key : A → K) (weight : A → ℤ) (z : K) :
    keySum (s.toList.map fun i => (key i,weight i)) z =
      ∑ i ∈ s, if key i = z then weight i else 0 :=
  keySum_finset s _ s.nodup_toList (by simp) key weight z

end listSum

end Word3.Stream.Rates
