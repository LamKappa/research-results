import Word3.CoreTable
import Word3.Banks

/-! Actual integer contents of the buffers at a fixed high tag, one
direct coset and one tail frequency. The packed input rows, auxiliary
entry contraction and inverse Walsh transform use common scales. -/
noncomputable section
namespace Word3.Frequency
open Contraction Transform Blocks Banks IntegerTable
open scoped Classical

variable {H A C B S D E W X : Type} {r k d : ℕ}
  [Fintype H] [Fintype A] [Fintype B] [Fintype S] [Fintype D] [Fintype E] [Fintype W] [Fintype X]
  [DecidableEq H] [DecidableEq S] [DecidableEq D] [DecidableEq E] [DecidableEq W]
  {plus : D → D → D} {merge : S → S → S} {K : Kernel D E plus} {Q : Kernel S W merge}

abbrev One (d k : ℕ) (H A D : Type) := (Pos d k → H) → (Pos d k → A) → (Pos d k → D) → ℤ
abbrev Two (d k : ℕ) (B X D : Type) := (Pos d k → B) → X → (Pos d k → D) → ℤ

def first (M : Map K) (x : One d k H A D) (a : Fin d → Fin k → L H A E) : ℤ :=
  fwd (M.axes _) (x (perm a).1 (perm a).2.1) (perm a).2.2

def second (M : Map K) (N : Map Q) (y : Two d k B X D) (p : X → Pos d k → S)
    (b : Fin d → Fin k → L B E W) : ℤ :=
  pool (M.axes _) (N.axes _) (y (perm b).1) p (perm b).2.2 (perm b).2.1

def atFreq (Z : SquareOf H E W A C B k r) (M : Map K) (N : Map Q)
    (x : One d k H A D) (y : Two d k B X D) (p : X → Pos d k → S)
    (h : Pos d k → H) (o : Pos d k → C) (w : Pos d k → W) : ℤ :=
  Kron.contract Z.left Z.right Z.out
    (Denom.pad (spread Z.ia d) (first M x))
    (Denom.pad (spread Z.ib d) (second M N y p))
    (spread Z.ic d (perm.symm (h,o,w)))

theorem contents {Z : SquareOf H E W A C B k r} (M : Map K) (N : Map Q)
    {T : Aux H C A B S D} (hZ : Z.Valid (Table.lift (entry K Q T)))
    (x : One d k H A D) (y : Two d k B X D) (p : X → Pos d k → S)
    (h : Pos d k → H) (o : Pos d k → C) (w : Pos d k → W) :
    (atFreq Z M N x y p h o w : ℚ) =
      Z.scale^d * priceCell (K.power (Pos d k)) (Q.power (Pos d k)) (aux T)
        (fun i j e => x i j e) (fun b i e => y b i e) p h o w := by
  rw [atFreq, synthesis hZ]
  simp only [first, second, Equiv.apply_symm_apply, fwd_val, pool_val]
  rw [← weighted]

def lower (Z : SquareOf H E W A C B k r) (M : Map K) (N : Map Q)
    (x : One d k H A D) (y : Two d k B X D) (p : X → Pos d k → S)
    (h : Pos d k → H) (o : Pos d k → C) (q : Pos d k → S) : ℤ :=
  rev (N.axes _) (atFreq Z M N x y p h o) q

theorem low_value {Z : SquareOf H E W A C B k r} (M : Map K) (N : Map Q)
    {T : Aux H C A B S D} (hZ : Z.Valid (Table.lift (entry K Q T)))
    (x : One d k H A D) (y : Two d k B X D) (p : X → Pos d k → S)
    (h : Pos d k → H) (o : Pos d k → C) (q : Pos d k → S) :
    (lower Z M N x y p h o q : ℚ) =
    ((N.axes (Pos d k)).scale:ℚ) * (Z.scale^d *
      merged (fun a b i => plus (a i) (b i)) (fun a b i => merge (a i) (b i)) (aux T)
        (fun i j e => x i j e) (fun b i e => y b i e) p h o q) := by
  rw [lower, rev_val]
  simp only [contents M N hZ, mul_assoc, ← Finset.mul_sum]
  rw [recover_all]

end Word3.Frequency
