import Word3.Serial
import Mathlib.Algebra.BigOperators.Fin
import Word3.OrbitResult
import Mathlib.Logic.Equiv.Fin.Basic

/-! Interfaces shared by the dense and correction paths. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit
open scoped Classical

abbrev Direct (p d : ℕ) := Fin d → ZMod p
abbrev Origin (d : ℕ) := Binary d
def ell (p d : ℕ) := d * Nat.log 2 p
abbrev Name (p d : ℕ) := Binary (ell p d)
abbrev Entry (S F D Y : Type) := (S × F) × (D × Y)

variable {p d ℓ j k : ℕ}

def front (hj : j ≤ ℓ) (ξ : Binary ℓ) : Binary j :=
  fun i => ξ ⟨i.val,lt_of_lt_of_le i.isLt hj⟩

def back (_hj : j ≤ ℓ) (ξ : Binary ℓ) : Binary (ℓ-j) :=
  fun i => ξ ⟨i.val+j,by omega⟩

def splice (hj : j ≤ ℓ) (s : Binary (ℓ-j)) (u : Binary j) : Binary ℓ :=
  fun i => if h : i.val < j then u ⟨i.val,h⟩ else s ⟨i.val-j,by omega⟩

def flip (hj : j ≤ ℓ) (u : Binary j) : Binary ℓ := splice hj 0 u

def weightOf (ξ : Binary ℓ) : ℕ := ∑ i, (ξ i).val * 2^i.val

def blockBits (p : ℕ) {d : ℕ} (ξ : Name p d) (i : Fin d) : Binary (Nat.log 2 p) :=
  fun j => ξ (finProdFinEquiv (i,j))

def digitRaw (p : ℕ) {d : ℕ} (ξ : Name p d) : Direct p d :=
  fun i => (weightOf (blockBits p ξ i) : ZMod p)

def originAt (p : ℕ) (t : ZMod 2) := t.val * 2^(Nat.log 2 p)

def bias (p : ℕ) (τ : Origin d) : Direct p d := fun i => (originAt p (τ i) : ZMod p)

def dig (p : ℕ) (τ : Origin d) (ξ : Name p d) : Direct p d := bias p τ + digitRaw p ξ

def Valid (p : ℕ) (τ : Origin d) (ξ : Name p d) : Prop :=
  ∀ i, originAt p (τ i) + weightOf (blockBits p ξ i) < p

def origin (z : Direct p d) : Origin d := fun i =>
  if (z i).val < 2^(Nat.log 2 p) then 0 else 1

def bitString (w x : ℕ) : Binary w := fun j => (x / 2^j.val : ℕ)

def nameOf (z : Direct p d) : Name p d := fun i =>
  let a : Fin d × Fin (Nat.log 2 p) := finProdFinEquiv.symm i
  bitString (Nat.log 2 p) ((z a.1).val - originAt p (origin z a.1)) a.2

def right [Fact p.Prime] (e z : Direct p d) : Direct p d :=
  fun i => (z i - e i) / 2

variable {α S F D Y I G T H A J : Type}

def shift (R : Shifts.Rows I ℓ k) (hj : j ≤ ℓ) (s : Binary (ℓ-j)) (u : Binary j) :
    I → Label k := Shifts.action R (splice hj s u)

def mass (a : Finset α) (x : α → Entry S F D Y) (w : α → ℤ)
    (s : S) (f : F) (d : D) (y : Y) : ℤ :=
  ∑ i ∈ a, if x i = ((s,f),(d,y)) then w i else 0

def rightTable [Fact p.Prime] (a : Finset α) (x : α → Entry (Direct p d) F D Y)
    (w : α → ℤ) (e : Direct p d) (τ : Origin d) (hj : j ≤ ell p d)
    (s : Binary (ell p d-j)) (u : Binary j) : F → D → Y → ℤ :=
  if Valid p τ (splice hj s u) then mass a x w (right e (dig p τ (splice hj s u))) else 0

abbrev Hi (I H A : Type) := I → H × A
abbrev Band (I T J : Type) := I → T × J

variable [Fintype G]

def offsets (b : Block G T H (A × J) A k) (ids : I → Fin b.batches) : I → Numeric T H (A × J) A :=
  fun i => b.offset (ids i)

variable [AddCommGroup H] [AddCommGroup A]

def frame (r : Hi I H A) (d : Band I T J) (e : Hi I H A) : I → Numeric T H (A × J) A :=
  fun i => ((d i).1, ((r i).1,(r i).2,(d i).2), e i - r i)

variable [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq G] [DecidableEq T] [DecidableEq H] [DecidableEq A] [DecidableEq J]
  [AddCommGroup T] [AddCommGroup J]

def At (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
    (b : Block G T H (A × J) A k) (x : I → Numeric T H (A × J) A)
    (ids : I → Fin b.batches) (z : I → Mark G k) : Prop :=
  ∀ i, receiver p b (ids i) (x i) ∧ provider p b (z i) ∧ decode p b (ids i) (z i) = x i

end Word3.Probe
