import BOne.Moments
import Word3.AnswerVector
import Word3.OriginalRows

/-! Values for every original target occurrence and the physical
decoder/output entry points. The data arguments to these entry points
are obligations of their caller. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192
open scoped Classical
namespace BOne.Size
open Word3 Word3.Rank Word3.Carry Word3.Labels Word3.Readback Word3.Select
open Word3.Zero.C5

variable {p m s q n κ w d k B : ℕ} [Fact p.Prime] {x : Instance}

def answer (R : Engine p m s) (n B κ k d : ℕ) (x : Instance) (j : Fin x.c) : Select.Row :=
  AnswerVector.assemble x B (n^κ) (2*p^k) j (selected p m s k n B κ x)
    (fun c : Pattern d => (sheet R n B κ k x (x.C j) c).data)

def output (R : Engine p m s) (n B κ k d : ℕ) (x : Instance) :=
  AnswerVector.serialize x (answer R n B κ k d x)

namespace Input
variable (h : Input x p m s q n k B κ d w) {R : Engine p m s} (he : Exact R)
include h he

theorem row (j : Fin x.c) : Select.row x j (answer R n B κ k d x j) :=
  AnswerVector.assemble_ok h.admissible (by have := h.base;omega) h.prime h.big j
    (h.consistent he j)

theorem answers : x.Answers (output R n B κ k d x) :=
  serialized_correct (h.row he) (AnswerVector.serialized x _)

theorem rows : x.Rows (output R n B κ k d x) := (h.answers he).rows

/-- A physical call to the bounded-support decoder with the three actual
channels from the proved dense read. Based on Word3.Selected.cell_run,
using the new threshold and keeping the new middle cut intact. -/
theorem terminal {D : Ram.Device} {y : Ram.Store} {o a : ℕ}
    (hd : d+1 ≤ a*((n+2).log2+1)) (u : Pattern d) (j : Fin x.c) (i : LH p m s)
    (hi : let z := (sheet R n B κ k x (x.C j) u).data i
          Word3.Zero.Low.Emit.Input o (2*p^k) (Cell.tgt B (n^κ) (x.C j) u)
            (z.unit ++ (z.count ++ z.signed)) y)
    (space : Word3.Zero.Low.Emit.footprint o (d+1) (2*p^k) ≤ D.words)
    (width : (n+2)^Word3.Zero.Low.Emit.degree o a (2*B-1) (2*B-1) (w+1) (2*p^k) ≤ D.limit) :
    let K := 2*p^k
    let dest := Word3.Zero.Low.output (Word3.Zero.Low.Emit.head o K) K
    let t := selected p m s k n B κ x u
    let r := live x t (x.C j) i
    Ram.Achieves D (Word3.Zero.Low.Emit.process o K (2*B-1)) y
       (Word3.Zero.Low.Emit.timeFactor o a (2*B-1) K * ((n+2).log2+1)^(2*K))
       fun out =>
         (out dest,out (dest+1)) = tally x B (n^κ) (x.C j) u r ∧
         (0 < out dest ↔ ∃ l j', (x.A l,x.B j') ∈ r ∧ x.A l+x.B j' = x.C j ∧
           u = pattern d B (shifted (n^κ) (x.A l)) (shifted (n^κ) (x.B j'))) ∧
         ∀ j' ≥ Word3.Zero.Low.Emit.footprint o (d+1) K, out j' = y j' := by
  intro K dest t r
  have cap := h.support u j i
  have hsub : r ⊆ Accounting.pairsAll x :=
    fun _ hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hb : 0 < B := by have := h.base;omega
  obtain ⟨z,clock,H,T,C,W,V,F⟩ := Word3.Zero.C5.retained_run (I := D.input) (R := D.length)
    h.admissible hb h.prime h.big hd j u hsub cap ((sheet R n B κ k x (x.C j) u).data i)
    (h.readouts he u j i) hi space width
  refine ⟨z,clock,H,T,?_,V,F⟩
  rw [← accepted_eq_positions h.admissible hb h.big u j hsub] at C W
  exact Prod.ext C W

theorem send {D : Ram.Device} {y : Ram.Store} {src : ℕ}
    (room : Word3.Copy.Room D src (4*x.c) (output R n B κ k d x))
    (h0 : y 0 = ((4*x.c:ℕ):ℤ)) (h1 : y 1 = (src:ℤ))
    (data : ∀ i < 4*x.c+6, y (src+i) = output R n B κ k d x i) :
    Ram.Achieves D Word3.Copy.output y (260+288*(4*x.c)) x.Answers :=
  AnswerVector.send _ (h.row he) room h0 h1 data

end Input
end BOne.Size
