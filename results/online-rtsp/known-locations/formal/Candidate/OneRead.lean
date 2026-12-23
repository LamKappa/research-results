import Candidate.SelectedPrice
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}


/-- The first field in the journal stores the nominal balance at a reading,
whereas in a local Refill.Check it records the charge since that exit began. -/
abbrev Journal := List Refill.Check

def bookExit (b t W : Rat) (l : List Refill.Check) : Journal :=
  (b,t,W)::l.map (fun x => (b-x.1,x.2))
def withinLimit (b : Rat) (l : Journal) := ∀ x ∈ l, x.1≤b
def boundedAt (Z F : Rat) (l : Journal) := ∀ x ∈ l, x.2.2+F≤x.1+Z
def inherited (b H Z F : Rat) (l : Journal) := ∀ x ∈ l, H+x.2.2+F≤b+Z

structure Transfers (b H T K : Rat) (l : Journal) : Prop where
  clock : withinLimit b l
  pass : ∀ (Z F : Rat), F ≤ T+Z → boundedAt Z F l → inherited b H Z F l → K+F ≤ T+Z

variable {l : Journal} {time : Rat}

theorem pass_empty (b H T : Rat) : Transfers b H T 0 [] :=
  ⟨by simp [withinLimit],fun _ _ f _ _ => by rw [Rat.zero_add];exact f⟩

theorem withinLimit.weaken (a : withinLimit b l) (u : b≤B) : withinLimit B l :=
  fun x m => Rat.le_trans (a x m) u

theorem Transfers.earlier (a : Transfers B U T K l) (used : B≤b)
    (credit : U≤max 0 (H+B-b)) : Transfers b H T K l := by
  refine ⟨a.clock.weaken used,fun Z F ok y z => a.pass _ _ ok y ?_⟩
  intro x m
  have a0 := a.clock x m;have a1 := y x m;have a2 := z x m
  grind

theorem Transfers.clear (a : Transfers B 0 T K l) (used : B≤b) (H : Rat) :
    Transfers b H T K l :=
  a.earlier used (by grind)

theorem Transfers.wait (a : Transfers (pivot*R) (nextCredit b H R) T K l)
    (used : pivot*R≤b) : Transfers b H T K l :=
  a.earlier used Rat.le_refl

theorem single_exit {reads : List Refill.Check} (off : ∀ x ∈ reads, 0≤x.1)
    (shrink : T ≤ b-S) (H time W r : Rat) :
    Transfers b H T (max 0 (Refill.keepCredit H S (min W r) reads-(b-S)+T))
       (bookExit b time W reads) := by
  constructor
  · intro x m
    rcases List.mem_cons.mp m with e|e
    · rw [e];exact Rat.le_refl
    · obtain ⟨x,k,rfl⟩ := List.mem_map.mp e
      have := off x k;dsimp only;grind
  · intro Z F f y z
    have a := z _ (List.mem_cons_self ..)
    dsimp only at a
    have q : Refill.keepCredit H S (min W r) reads≤b-S+Z-F := by
      apply (Route.Tariff.maxFold ..).mpr
      constructor
      · grind
      · intro x m
        obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
        have u := y (b-x.1,x.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,k,rfl⟩))
        dsimp only at u;grind
    grind

theorem Transfers.same {reads : List Refill.Check} (off : ∀ x ∈ reads, 0≤x.1)
    (H time W r : Rat) :
    Transfers b H (b-S) (Refill.keepCredit H S (min W r) reads) (bookExit b time W reads) := by
  have q := single_exit (b:=b) (S:=S) (T:=b-S) off Rat.le_refl H time W r
  have n := (Refill.top_credit H S (min W r) reads).1
  rw [show max 0 (Refill.keepCredit H S (min W r) reads-(b-S)+(b-S))=
    Refill.keepCredit H S (min W r) reads by grind] at q
  exact q

end OnlineRTSP.Listing

