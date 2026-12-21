import Word3.Blocks
import Word3.IntegerTable

/-! Relabel complete tensor powers without treating the outer permutation
as part of the coefficients. The scale is uniform across every output. -/
noncomputable section
namespace Word3.Blocks
open Contraction Transform IntegerTable
open scoped Classical

abbrev Pos (d k : ℕ) := Fin d × Fin k
variable {d k r : ℕ}

def coords {Z : Type} : (Fin d → Fin k → Z) ≃ (Pos d k → Z) :=
  ⟨Function.uncurry, Function.curry,fun _ => rfl,fun _ => rfl⟩

def perm {H A E : Type} :
    (Fin d → Fin k → L H A E) ≃ L (Pos d k → H) (Pos d k → A) (Pos d k → E) :=
  coords.trans unzip

variable {D S E W H A B C : Type}
  [Fintype D] [Fintype S] [Fintype E] [Fintype W]
  [DecidableEq D] [DecidableEq S] {plus : D → D → D} {merge : S → S → S}
  [DecidableEq H] [DecidableEq E] [DecidableEq W]

theorem coeff (K : Kernel D E plus) (Q : Kernel S W merge) (T : Aux H C A B S D)
    (a : Fin d → Fin k → L H A E) (v : Fin d → Fin k → L H C W)
    (b : Fin d → Fin k → L B E W) :
    Table.lift (Table.lift (entry K Q T)) a v b =
    entry (K.power (Pos d k)) (Q.power (Pos d k)) (aux T) (perm a) (perm v) (perm b) := by
  have eq := entry_product K Q T (coords a) (coords v) (coords b)
  rw [Fintype.prod_prod_type] at eq
  exact eq

variable [Fintype H] [Fintype A] [Fintype B]

abbrev SquareOf (H E W A C B : Type) (k r : ℕ) :=
  Square (Fin k → L H A E) (Fin k → L H C W) (Fin k → L B E W) r

theorem reindex (K : Kernel D E plus) (Q : Kernel S W merge) (T : Aux H C A B S D)
    (x : (Fin d → Fin k → L H A E) → ℤ) (y : (Fin d → Fin k → L B E W) → ℤ)
    (v : Fin d → Fin k → L H C W) :
    sum (Table.lift (entry K Q T)) x y v =
      ∑ a, ∑ b, entry (K.power (Pos d k)) (Q.power (Pos d k)) (aux T)
      a (perm v) b * (x (perm.symm a) : ℚ) * (y (perm.symm b) : ℚ) := by
  unfold sum
  refine Fintype.sum_equiv perm _ _ (fun a => ?_)
  refine Fintype.sum_equiv perm _ _ (fun b => ?_)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, coeff]

theorem synthesis {P : SquareOf H E W A C B k r}
    {K : Kernel D E plus} {Q : Kernel S W merge} {T : Aux H C A B S D}
    (hP : P.Valid (Table.lift (entry K Q T)))
    (x : (Fin d → Fin k → L H A E) → ℤ) (y : (Fin d → Fin k → L B E W) → ℤ)
    (v : Fin d → Fin k → L H C W) :
    (Kron.contract P.left P.right P.out (Denom.pad (spread P.ia d) x)
      (Denom.pad (spread P.ib d) y) (spread P.ic d v) : ℚ) =
    P.scale^d * ∑ a, ∑ b, entry (K.power (Pos d k)) (Q.power (Pos d k)) (aux T)
      a (perm v) b * (x (perm.symm a) : ℚ) * (y (perm.symm b) : ℚ) := by
  rw [exact_scaled P hP, reindex]

end Word3.Blocks
