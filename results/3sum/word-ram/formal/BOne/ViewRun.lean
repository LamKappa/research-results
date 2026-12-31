import BOne.ViewTerms
import BOne.ActiveGrid

/-! The first front score over all active observations, paid for
one group at a time. The span is constant apart from input tables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
open BOne.Screen BOne.Flag
variable {J b : ℕ} (T : Certificate p m J b)
    {t : X → ℕ}

open Finset
variable {r : (x : X) → Scheme p m (s x)}
    {d : (x : X) → ShiftWord p m J (s x)}

theorem at_shift (h : Readable B p m s D) (k : FrontMap B p m s P)
    (w : NatFast B t) (hd : Series B d) :
    Scalar B (fun _ => 1) (fun x => (T.pane (d x)).views+1)
      (fun x => atShift T (D x) (P x) (t x) (d x)) := by
  have : ∀ j, Nonempty (T.L.Views j) := view_pos T
  simp_rw [←view_width]
  refine scalar (L:=fun x => Mixed.width T.L.Views (d x)) ?_
  intro Y G π e
  refine Mixed.eval T.L.Views (h.length.pull e) (hd.pull e)
    (f:=fun y => observation T (D (π y)) (P (π y)) (t (π y)) (d (π y))) ?_
  intro Z H ρ j v hv
  have u := e.chain j
  have test := left_read T (h.pull u) (k.pull u) (u.nat w)
    (w:=fun z => representative (v z)) (hv.map fun a => T.L.blank a.2)
  exact int_branch test

def visits (s : X → ℕ) (x : X) :=
  1+((∑ d ∈ T.Active (s x), ((T.pane d).views+1))+
    4*Fintype.card (GAlphabet p m J)^s x)

theorem observed (h : Readable B p m s D) (k : FrontMap B p m s (fun x => paintFront (r x)))
    (w : NatFast B t) (gain : Access B s (fun x => Names.gain T.g (b*s x))) :
    Scalar B (fun _ => 3) (visits T s) (fun x => (scoreY T (D x) (r x) (t x):ℤ)) := by
  have jobs : Cases B s (fun _ => 1)
      (fun _ d => (T.pane d).views+1)
      (fun x d => atShift T (D x) (paintFront (r x)) (t x) d) := by
    intro Y G π e j hj
    exact at_shift T (h.pull e) (k.pull e) (e.nat w) hj
  have c := jobs.filter (Fintype.equivFin _) Fintype.card_pos h.length
    (fun x => T.Active (s x)) (fun ⦃_ _ _⦄ e i hi => active T (h.length.pull e) (gain.pull e) hi)
  exact c.replace fun x _ => tally T (D x) (r x) (t x)

end BOne.Emitter
