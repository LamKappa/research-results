import Word3.Seed
import Word3.ProbeResident

/-! All three final input arrays are generated from the same signed
instance, the same row choices and the same incident labels. -/
noncomputable section
set_option maxRecDepth 8000
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 2400000
set_option autoImplicit false
namespace Word3.Seed
open Probe.Axes Routes Carry

variable {p κ m a v d n w : ℕ} [Fact p.Prime]
variable (s : Kit κ p m a) (x : Instance)

def emit (v radix offset : ℕ) (q : Pattern d) : Emit p m (a*v) :=
  fun fa fb => initial s (retained s.block (a*v) x radix offset q) fa fb
    (Nat.le_of_lt_succ (selected p m (a*v) (tailRows p m (a*v))).isLt)

def assembled (v radix offset : ℕ) (q : Pattern d) (j : Fin x.c)
    (e : Rank.Dig p (highRows p m (a*v))) :=
  tables s.block (a*v) x radix offset q (emit s x v radix offset q) j e

def tag (v radix offset : ℕ) (q : Pattern d) :=
  Rank.selectedTags p x radix offset rankOrder (highRows p m (a*v))
    (lowRows p m (a*v)) (tailRows p m (a*v))
    (reports s.block (a*v) x radix offset) q

theorem unmerged (v radix offset : ℕ) (q : Pattern d) (j : Fin x.c)
    (e : Rank.Dig p (highRows p m (a*v))) :
    assembled s x v radix offset q j e = Word3.Cell.required x d radix offset (2*p^rankOrder)
      (Labels.live x (tag s x v radix offset q) (x.C j) e) := by
  apply readouts (B := s.serial) _ _ _ _ _ _ _ s.valid (by have := s.cfg.psize;omega)
  intro fa fb
  exact supplied s _ fa fb _

def sheet (v radix offset : ℕ) (j : Fin x.c) (q : Pattern d) :
    Readback.Sheet (Rank.Dig p (highRows p m (a*v))) where
  first := Readback.tally x radix offset (x.C j) q
    (Readback.pieces x (tag s x v radix offset q) (x.C j) none)
  second := Readback.tally x radix offset (x.C j) q
    (Readback.pieces x (tag s x v radix offset q) (x.C j) (some none))
  data := assembled s x v radix offset q j

theorem assembled_consistent (hn : Scale.cutoff κ m a ≤ n) (hx : Admissible x n κ w) (j : Fin x.c) :
    let v := Scale.outer m a n
    Readback.Consistent x (Scale.base κ) (n^κ) p (2*p^rankOrder) (x.C j)
      (tag s x (d := Scale.internal κ n) v (Scale.base κ) (n^κ))
      (sheet s x v (Scale.base κ) (n^κ) j) := by
  intro v
  have ok := Scale.size_ok s.cfg hn hx
  have hb := ok.base
  have hp := ok.prime
  refine Rank.selected_readback (h := highRows p m (a*v)) (l := lowRows p m (a*v))
    (t := tailRows p m (a*v)) (S := reports s.block (a*v) x (Scale.base κ) (n^κ))
    hx (by omega) (by omega) ok.big (by decide : 0 < rankOrder)
    (reports_valid _ _ _ _ _ (by have := s.cfg.psize;omega))
    (ok.dims.threshold ok.size ok.order ok.degree ok.base ok.small ok.large)
    j _ (fun _ => rfl) (fun _ => rfl) ?_
  exact fun q e => unmerged s x v _ _ q j e

end Word3.Seed
