import BOne.ProjectedCells
import Word3.Collision

/-! A functional (not time-bounded) caller of the dense engine.
It asks for exactly the three moment channels used by the retained
decoder. Unit weights determine the support even at signed cancellation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6000
open scoped Classical
namespace BOne.Size
open Word3 Word3.Rank Word3.Grouped Word3.Labels Word3.Carry Word3.Cell
open Word3.Readback Word3.Zero
variable {p m s q n κ w d k B : ℕ} [Fact p.Prime]

abbrev Engine (p m s : ℕ) :=
  Seven.Data p m s → Site (GridHigh p m s) (GridSite p m s) → GridHigh p m s → ℤ

def Exact (R : Engine p m s) := ∀ D z y, R D z y = D.raw z y

def weighted (R : Engine p m s) (x : Instance) (D : Tags (LH p m s) (LL p m s)) (K : ℕ)
    (z : ℤ) (a : LH p m s) (f g : ℤ → ℤ) :=
  let L := leftBank x D
  let M := rightBank x D
  let T := targetBank x D
  ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
    R (Buckets.layer L M T f g i j (T.index z)) (T.site z) ((adapter p m s).scanY (D.target z) a)

def reads (R : Engine p m s) (x : Instance) (D : Tags (LH p m s) (LL p m s))
    (K b off dim : ℕ) (z : ℤ) (a : LH p m s) (f g : ℤ → ℤ)
    (j : ℕ) (t : Term (dim+1) j) :=
  weighted R x D K z a (fun i => f i * factor xTerm (src dim b off i) t)
    (fun i => g i * factor yTerm (src dim b off i) t)

def tables (R : Engine p m s) (x : Instance) (D : Tags (LH p m s) (LL p m s))
    (K b off dim : ℕ) (z : ℤ) (a : LH p m s) : Cell.Tables where
  unit := rowsSpec (2*(2*K)) (reads R x D K b off dim z a (fun _ => 1) (fun _ => 1))
  count := rowsSpec (2*K) (reads R x D K b off dim z a (channel x.A) (channel x.B))
  signed := rowsSpec (2*K) (reads R x D K b off dim z a (mass x.A x.f) (mass x.B x.g))

def sheet (R : Engine p m s) (n B κ k : ℕ) (x : Instance) (z : ℤ) (c : Pattern d) :
    Sheet (LH p m s) :=
  let T := selected p m s k n B κ x c
  { first := Collision.read x T B (n^κ) z c false
    second := Collision.read x T B (n^κ) z c true
    data := tables R x T (p^k) B (n^κ) d z }

namespace Input
variable {x : Instance} (h : Input x p m s q n k B κ d w) {R : Engine p m s} (he : Exact R)
include h he

theorem weighted_eq (c : Pattern d) (j : Fin x.c) (a : LH p m s) (f g : ℤ → ℤ) :
    let T := selected p m s k n B κ x c
    weighted R x T (p^k) (x.C j) a f g = bilinear (live x T (x.C j) a) f g := by
  intro T
  refine Eq.trans ?_ (h.read c j a f g)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => he _ _ _

theorem readouts (c : Pattern d) (j : Fin x.c) (a : LH p m s) :
    let T := selected p m s k n B κ x c
    tables R x T (p^k) B (n^κ) d (x.C j) a =
      required x d B (n^κ) (2*p^k) (live x T (x.C j) a) := by
  intro T
  have eq (f g : ℤ → ℤ) : reads R x T (p^k) B (n^κ) d (x.C j) a f g =
      expandedRead (live x T (x.C j) a) (src d B (n^κ)) (src d B (n^κ)) f g :=
    funext fun r => funext fun t => h.weighted_eq he c j a _ _
  simp only [tables,required,readSpec,eq]

theorem consistent (j : Fin x.c) :
    Consistent x B (n^κ) p (2*p^k) (x.C j) (selected (d:=d) p m s k n B κ x)
      (sheet R n B κ k x (x.C j)) := by
  have hb : 0 < B := by have := h.base;omega
  exact ⟨fun c => Collision.read_eq h.admissible hb h.big j _ c false,
    fun c => Collision.read_eq h.admissible hb h.big j _ c true,
    fun c a => h.readouts he c j a,fun c a => h.support c j a,
    fun c r _ hg => true_projection x B (n^κ) c (x.C j)
      (selectedPlan p x B (n^κ) k (high m s) (middle m s) (rest m s) (empty p d) c) r hg⟩

theorem totals (j : Fin x.c) :
    (∑ a : Select.Lane d (LH p m s),
      Readback.eval B (n^κ) (2*p^k) (x.C j) (sheet R n B κ k x (x.C j)) a) =
      (((x.pairs j).length:ℤ),x.weighted j) :=
  Readback.totals h.admissible (by have := h.base;omega) h.prime h.big j (h.consistent he j)

end Input
end BOne.Size
