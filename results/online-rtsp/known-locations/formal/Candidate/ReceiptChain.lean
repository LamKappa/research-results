import Candidate.OneRead
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}


/-- A suffix charge may use one record per group or omit that group. -/
inductive Reads : List Journal → Rat → Prop
| nil : Reads [] 0
| skip {l L F} : Reads L F → Reads (l::L) F
| use {l L F x} : x∈l → Reads L F → Reads (l::L) (x.2.2+F)

def Common (Z : Rat) : List Journal → Prop
| [] => True
| l::L => (∀ F, Reads L F → boundedAt Z F l) ∧ Common Z L

def Clocked (b : Rat) (L : List Journal) := ∀ l∈L, withinLimit b l

variable {l : Journal} {L : List Journal} {F : Rat}

theorem Clocked.weaken (w : Clocked b L) (k : b≤B) : Clocked B L :=
  fun i y => (w i y).weaken k

theorem Reads.pay (r : Reads L F) (price : Common Z L) (times : Clocked b L)
    (nn : 0≤b) (z : 0≤Z) : F≤b+Z := by
  induction r with
  | nil => grind
  | skip _ ih =>
    rw [Common] at price
    exact ih price.2 (fun x m => times x (.tail _ m))
  | @use l L F x m rest _ =>
    rw [Common] at price
    have u := price.1 F rest x m
    have v := times l (.head _) x m
    grind

def Covered (b H Z : Rat) (L : List Journal) :=
  ∀ F, Reads L F → H+F≤b+Z

theorem from_zero (price : Common Z L) (times : Clocked b L) (nn : 0≤b) (z : 0≤Z) :
    Covered b 0 Z L := by
  intro F r;rw [Rat.zero_add];exact r.pay price times nn z

theorem onto_tail (price : Common Z (l::L)) (times : Clocked T L) (nn : 0≤T)
    (z : 0≤Z) (a : Covered b H Z (l::L)) (u : Transfers b H T K l) :
    Covered T K Z L := by
  intro F f
  rw [Common] at price
  apply u.pass _ _ (f.pay price.2 times nn z) (price.1 _ f)
  intro x m
  have h := a _ (Reads.use m f);grind

theorem covered_empty (u : Covered 0 H Z []) : H≤Z := by
  have := u 0 .nil;grind

end OnlineRTSP.Listing

