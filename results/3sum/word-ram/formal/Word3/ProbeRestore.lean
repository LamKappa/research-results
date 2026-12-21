import Word3.ProbeMeet

/-! Completing the physical word and distributing the row correction into
a part determined by the query and a linear part depending only on free bits. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Phys
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {G T H A J I : Type} {k n : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I n k) (g : Binary n) (t : I → Tag k)

def restore (x : Row I T H A J) (y : Hi I H A)
    (u : FreeStrings b.design R g t) (i : I) : Word G :=
  let s := oldLayout b.design t i
  let s' := newLayout b.design R g t i
  let r := offset b.design R g i
  let obs := views p b.common b.row b.src s s' r (raw b ids x y i)
  Function.curry (merge (moved s r) (source s') obs.1 obs.2 (u i))

def rowValue (x : Row I T H A J) (y : Hi I H A)
    (u : FreeStrings b.design R g t) (i : I) :=
  encode p b.common b.row false (newLayout b.design R g t i) (restore p b ids R g t x y u i)

def change (u : FreeStrings b.design R g t) (i : I) :=
  maps p b.common b.row (vector p (looseWord (oldLayout b.design t i)
    (newLayout b.design R g t i) (offset b.design R g i) (u i)))

def noneFree : FreeStrings b.design R g t := fun _ _ => false

def translatedRow (x : Row I T H A J) (y : Hi I H A) (u : FreeStrings b.design R g t) :=
  fun i => rowValue p b ids R g t x y u i + (b.offset (ids i)).2.1

def result (x : Row I T H A J) (y : Hi I H A) (u : FreeStrings b.design R g t) :
    Hi I H A × Band I T J :=
  let v := translatedRow p b ids R g t x y u
  (fun i => ((v i).1,(v i).2.1) - y i,
    fun i => (b.tag (t i + (action R g i).2) + (b.offset (ids i)).1,(v i).2.2))

def extra (u : FreeStrings b.design R g t) : Hi I H A × Band I T J :=
  let v := change p b R g t u
  (fun i => ((v i).1,(v i).2.1),fun i => (0,(v i).2.2))

def adapter : Adapter (Hi I H A) (Band I T J) (FreeStrings b.design R g t) (Inter I G) where
  ask := rowKey p b ids R g t
  offer := srcKey p b ids R g t
  fixed x y := result p b ids R g t x y (noneFree b R g t)
  extra := extra p b R g t

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq T] in
theorem change_eq {x : Row I T H A J} {y : Hi I H A} (hx : Fits p b ids R g t x y)
    (u : FreeStrings b.design R g t) (i : I) :
    rowValue p b ids R g t x y u i =
      rowValue p b ids R g t x y (noneFree b R g t) i + change p b R g t u i :=
  linear_completion _ _ _ p b.common b.row
    (joined _ _ _ p b.common b.row b.src (raw b ids x y i) (hx i).2) (u i)

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq T] in
theorem result_eq {x : Row I T H A J} {y : Hi I H A} (hx : Fits p b ids R g t x y)
    (u : FreeStrings b.design R g t) :
    result p b ids R g t x y u =
      (adapter p b ids R g t).fixed x y + (adapter p b ids R g t).extra u := by
  apply Prod.ext <;> funext i <;> apply Prod.ext <;>
    simp only [adapter,result,extra,translatedRow,change_eq p b ids R g t hx u i,
      Pi.add_apply,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> abel

variable [Fintype I] [DecidableEq I]

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq T] [Fintype I] [DecidableEq I] in
theorem adapter_fits (x : Row I T H A J) (y : Hi I H A) :
    (adapter p b ids R g t).offer y = (adapter p b ids R g t).ask x ↔ Fits p b ids R g t x y :=
  match_iff p b ids R g t x y

omit [DecidableEq T] in
theorem admissible_count :
    (admissible (adapter p b ids R g t)).card ≤
      2^(4*Fintype.card G*Fintype.card I - totalCount b.design R g t) := by
  refine le_trans ?_ (numeric_tuples_count b.design R g t p b.common b.row b.src)
  apply card_le_card_of_injOn (fun x => raw b ids x.1 x.2)
  · intro x hx
    have ht := (adapter_fits p b ids R g t x.1 x.2).mp (mem_filter.mp hx).2
    exact Fintype.mem_piFinset.mpr fun i => (ht i).2
  · intro x hx y hy he
    have ht := (adapter_fits p b ids R g t x.1 x.2).mp (mem_filter.mp hx).2
    have ht' := (adapter_fits p b ids R g t y.1 y.2).mp (mem_filter.mp hy).2
    exact raw_inj b ids (fun i => (ht i).1.trans (ht' i).1.symm) he

end Word3.Probe.Phys
