import Word3.LinkShift
import Word3.LinkLocal

/-! One physical completion is split into its consecutive variable-size
components. Only the within-block permutation is a fixed finite map.
No table depending on the number of blocks is embedded in the code. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}

variable {G : Type} [Fintype G] [DecidableEq G] (D : Design G k)

def stringsAt (s : Shift k) (t : Tag k) :
    Binary (localCount D s t) ≃
      Remainder (D.2 t) (D.2 (t+s.2)) (displacement D s.1) :=
  Fintype.equivOfCardEq ((binary_card _).trans (remainder_count _ _ _).symm)

section
variable {r l : ℕ} (R : Shifts.Rows (Fin r) l k) (g : Binary l) (t : Fin r → Tag k)

def pieces (i : Fin r) := localCount D (action R g i) (t i)

def unpackFree (z : ℕ) : FreeStrings D R g t :=
  fun i => stringsAt D (action R g i) (t i) (portion (pieces D R g t) z i)

theorem free_inj {i j : ℕ}
    (hi : i < Fintype.card (FreeStrings D R g t)) (hj : j < Fintype.card (FreeStrings D R g t))
    (e : unpackFree D R g t i = unpackFree D R g t j) : i=j := by
  rw [free_count] at hi hj
  apply portions_inj (pieces D R g t) hi hj
  funext a
  exact (stringsAt D (action R g a) (t a)).injective (congrFun e a)

def wordPart (s : Shift k) (t : Tag k) (x : Binary (4*Fintype.card G)) : Word G :=
  looseWord (D.2 t) (D.2 (t+s.2)) (displacement D s.1)
    (stringsAt D s t (fun j => x (Fin.castLE (count_le D s t) j)))

theorem wordPart_eq (z : ℕ) (i : Fin r) :
    wordPart D (action R g i) (t i)
      (segment (4*Fintype.card G) z (shiftBy (pieces D R g t) i)) =
    Loose D R g t (unpackFree D R g t z) i := rfl

end

variable {R : (x : X) → Shifts.Rows (Fin (a x)) (n x) k}
    {g : (x : X) → Binary (n x)} {t : (x : X) → Fin (a x) → Tag k} {z : X → ℕ}

omit [DecidableEq G] in
theorem free_width (w : Width C a)
    (hs : Series C (N:=a) (fun x => action (R x) (g x))) (ht : Series C t) :
    Width C (fun x => totalCount D (R x) (g x) (t x)) :=
  width_sum w (hs.pair ht) (fun z => localCount D z.1 z.2)

theorem free_size (w : Width C a)
    (hs : Series C (N:=a) (fun x => action (R x) (g x))) (ht : Series C t) :
    NatFast C (fun x => Fintype.card (FreeStrings D (R x) (g x) (t x))) :=
  ((free_width D w hs ht).capacity 2).change fun x => (free_count D (R x) (g x) (t x)).symm

theorem free_series (w : Width C a)
    (hs : Series C (N:=a) (fun x => action (R x) (g x))) (ht : Series C t) (hz : NatFast C z) :
    Series C (N:=a) (fun x => Loose D (R x) (g x) (t x)
      (unpackFree D (R x) (g x) (t x) (z x))) :=
  (hs.pair ht).zip (segment_series w (hs.pair ht)
    (fun y => localCount D y.1 y.2) hz (4*Fintype.card G))
    (fun y => wordPart D y.1 y.2)

end Word3.Probe.Link
