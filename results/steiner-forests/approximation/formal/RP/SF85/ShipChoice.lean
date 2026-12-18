import RP.SF85.PortShelves
namespace R85.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [QCode V] [QCode I] [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m : Bucket.Dial} {n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}

open Bucket Net
variable {y₀ : I → ℚ} {j₀ : I → ℕ} {ls : List (Finset (Spec V I))}

variable (hy : ∀ i ∈ S, 0 < y₀ i)
variable {pv : V × V}

def each (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :
    Option (key S) → Posted V
  | none => (0,direct g)
  | some e => (top m y₀ (names y₀ S (labels m y₀ S.card S) e),
      (decks g a y₀ u m S e).cost)

def how (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :
    Option (key S) → Router g a
  | none => immediate g a
  | some e => (decks g a y₀ u m S e).dispatch

def preferred (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) :=
  ForestDP.argmin (fun k => listPrice v (each g a y₀ u m S k)) univ.serial none

def bookRow (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) := each g a y₀ u m S (preferred g a y₀ u m S v)

def sendBy (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) := how g a y₀ u m S (preferred g a y₀ u m S v) v.1 v.2

def amount (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) :=
  if Net.Band.Desk.can g univ v.1 v.2 then listPrice v (bookRow g a y₀ u m S v) else 0

def weight (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial)
    (S : Finset I) (v : V × V) := (bookRow g a y₀ u m S v).1

def Clean (g : Net V E D) (a : I → Pouch D) (y₀ u : I → ℚ) (m : Dial) (S : Finset I) :=
  ∀ e, (decks g a y₀ u m S e).first=none

include hy in
theorem each_ok (hc : Clean g a y₀ u m S) (k : Option (key S)) :
    let t := each g a y₀ u m S k
    Delivers g a S u t.1 t.2 (overhead m S) (how g a y₀ u m S k) := by
  cases k with
  | none => exact (start_here g a u).allow (empty_subset _) (Nat.zero_le _)
  | some e =>
    have hs : names y₀ S (labels m y₀ S.card S) e ⊆ S := filter_subset _ _
    exact ((decks_ok g a u m hy e).clean (hc _)).2.allow hs (overhead_mono _ hs)
end
end R85.Parcel.Dispatch

