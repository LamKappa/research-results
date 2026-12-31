import BOne.JoinBudget

/-! Pay for the exact count of all matching original tuples.
The materialized shift table is shared by all tags. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)
variable {X Y : Type} {B : Context X} {G : Context Y} {π : Y → X} {s : X → ℕ}
    {D : (x : X) → Seven.Data p m (s x)} {P : (x : X) → Certificate.Dye p m (s x)}
    {d : (x : X) → ShiftWord p m J (s x)} {t : (x : X) → Tag p m (s x)}

def score (D : Seven.Data p m n) (P : Certificate.Dye p m n) :=
  ∑ d ∈ T.Active n, matchesFor T.book D P d

def work (p m : ℕ) (s : X → ℕ) (x : X) := 1+cells p m s x

theorem count_run (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (large : ∀ x, 100 ≤ level p m (s x))
    (h : Readable B p m s D) (u : Marked B p m s P)
    (y : ∀ x, probes T (D x) (P x) ≤ level p m (s x)^timeBits)
    (gain : Access B s (fun x => Names.gain T.g (b*s x))) :
    Arrays.Num B (work p m s) (testCost p m s) (fun x => score T (D x) (P x)) := by
  have a := (counts T h u).run big hm hn gain
  have z := a.pay (NatFast.const B 1)
  refine (z.factor (L:=testCost p m s) 2 ?_).replace ?_
  · intro x
    have e : totalCost T (countTask T (D x) (P x)) (D x) (P x) ≤ testCost p m s x :=
      count_price T (D x) (P x) big hm (hn x) (large x) (y x)
    have t := cost_pos p m s x
    change 1+totalCost T (countTask T (D x) (P x)) (D x) (P x) ≤ _
    omega
  · intro x j
    exact congrFun (amount T (D x) (P x)) j

end BOne.Join
