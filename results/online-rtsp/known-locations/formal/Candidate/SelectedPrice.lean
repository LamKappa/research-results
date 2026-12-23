import Candidate.PricingRoute
namespace OnlineRTSP.Enclose
open Listing Deterministic

abbrev Book := Nat → Schedule
def ClosedBook (b : Book) := ∀ i, i<6 → (b i).accept i initialBox=true

def candidates (b : Book) (p h X : Rat) :=
  (b (Listing.winner p h X)).find p X initialBox
def select (b : Book) (p h X w : Rat) :=
  pick (candidates b p h X) p h X w

structure Result (b : Book) (c : Code) (p h X w : Rat) : Prop where
  syntaxOk : syntaxOK c=true
  admissible : c.OK p X
  tail : ExactTail c p X
  executable : c.tag≠0
  pays : best p h X ≤ c.value p h X w
  under : h < p → c ∈ candidates b p h X ∧ best p h X < c.value p h X w
  over : p ≤ h → c=settles

variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem decided {f : Book} (b : ClosedBook f) (s : Situation p h X w) :
    Result f (select f p h X w) p h X w := by
  have offers (v : h < p) : Offered (Listing.winner p h X) (candidates f p h X) p h X w :=
    Schedule.routes (start_here s) s (Rat.le_of_lt v) (b _ (winner_lt p h X))
  have u := which s (l:=candidates f p h X) (fun v => (offers v).available)
  have high (e : p≤h) : select f p h X w=settles := by rw [select,pick,ite_eq_left e]
  have extra : syntaxOK (select f p h X w)=true ∧ ExactTail (select f p h X w) p X := by
    by_cases v : h<p
    · exact (offers v).details _ (u.2.2.2 v).1
    · rw [high (by grind)]
      exact ⟨by decide +kernel,fun r => False.elim (by simp [settles] at r)⟩
  exact ⟨extra.1,u.1,extra.2,u.2.1,u.2.2.1,u.2.2.2,high⟩

end OnlineRTSP.Enclose
