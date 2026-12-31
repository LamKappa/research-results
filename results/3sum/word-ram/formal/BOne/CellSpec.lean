import BOne.ShapeCompat
import BOne.Moments

/-! Mathematical reference for the physical moment archive at B1
dimensions. A cell is indexed by the original target and a high label.
The separate assembly theorem uses the ledger for direct collisions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
namespace BOne.Seed
open Word3 Word3.Carry BOne.Dims
variable {p κ m a v d n w : ℕ} [Fact p.Prime]
variable (T : Setup.Rig κ p m a) (x : Instance)

def tag (_T : Setup.Rig κ p m a) (x : Instance) (v radix offset : ℕ) (q : Pattern d) :=
  Rank.selectedTags p x radix offset Size.order (highRows p m (a*v))
    (lowRows p m (a*v)) (colorRows p m (a*v)) (Size.empty p d) q

def assembled (v radix offset : ℕ) (q : Pattern d) (j : Fin x.c)
    (e : Rank.Dig p (highRows p m (a*v))) :=
  Cell.required x d radix offset (2*p^Size.order)
    (Labels.live x (tag T x v radix offset q) (x.C j) e)

def sheet (v radix offset : ℕ) (j : Fin x.c) (q : Pattern d) :
    Readback.Sheet (Rank.Dig p (highRows p m (a*v))) where
  first := Readback.tally x radix offset (x.C j) q
    (Readback.pieces x (tag T x v radix offset q) (x.C j) none)
  second := Readback.tally x radix offset (x.C j) q
    (Readback.pieces x (tag T x v radix offset q) (x.C j) (some none))
  data := assembled T x v radix offset q j

theorem assembled_consistent (hn : cutoff κ p m a ≤ n) (hx : Admissible x n κ w)
    (j : Fin x.c) :
    let v := outer p m a n
    Readback.Consistent x (base κ) (n^κ) p (2*p^Size.order) (x.C j)
      (tag T x (d:=internal κ n) v (base κ) (n^κ))
      (sheet T x v (base κ) (n^κ) j) := by
  intro v
  have r := size_ok T hn hx
  have hb := r.base
  have hp := r.prime
  exact Rank.selected_readback (h:=highRows p m (a*v)) (l:=lowRows p m (a*v))
    (t:=colorRows p m (a*v)) (S:=Size.empty p (internal κ n)) hx (by omega) (by omega)
    r.big r.pos Size.valid_empty
    (r.size.threshold (by have := r.many;omega) r.degree r.base r.small r.large)
    j _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem agrees {R : Size.Engine p m (a*outer p m a n)} (he : Size.Exact R)
    (hn : cutoff κ p m a ≤ n) (hx : Admissible x n κ w) (j : Fin x.c)
    (c : Pattern (internal κ n)) :
    sheet T x (outer p m a n) (base κ) (n^κ) j c =
      Size.sheet R n (base κ) κ Size.order x (x.C j) c := by
  have r := size_ok T hn hx
  have hb : 0 < base κ := by have := r.base;omega
  let L := tag T x (outer p m a n) (base κ) (n^κ) c
  have a := Collision.read_eq hx hb r.big j L c false
  have b := Collision.read_eq hx hb r.big j L c true
  have z := funext (r.readouts he c j)
  unfold sheet Size.sheet
  dsimp only
  rw [z]
  exact congrArg₂ (fun i j' => Readback.Sheet.mk i j' _) a.symm b.symm

end BOne.Seed
