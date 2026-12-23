import Candidate.ScaledSale
namespace OnlineRTSP.Enclose
open Listing Deterministic
variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}


def syntaxOK (c : Code) :=
  decide (c.tag ≤ 7 ∧ c.steps ≤ 20000 ∧ c.j ≤ 7 ∧ c.chain ≤ 10000 ∧ c.theta ≤ 100)
def checkRate (i : Nat) (t : Tile) (c : Code) :=
  syntaxOK c &&
  (if c.tag<4 then earlyCheck i t c else
    portionCheck c t && (if c.tag=4 then holdCheck c t else saleTest i t c))
def rateLine (i : Nat) (t : Tile) (c : Code) :=
  if c.tag<4 then earlyLine i t c else
  if c.tag=4 then holdLine i t c else saleLine i t c
def ordinary (i : Nat) (t : Tile) (z : Chart) (m : List Code) :=
  m.all (checkRate i t) && z.check t (m.map (rateLine i t))

theorem line_valid (k : Within t p X) (s : Situation p h X w)
    (ok : checkRate i t c=true) : Certified i t p h X w c (rateLine i t c) := by
  have u := (Bool.and_eq_true_iff.mp ok).2
  unfold rateLine;split
  · rename_i tag
    rw [ite_eq_left tag] at u
    exact early k tag u
  · rename_i tag
    rw [ite_eq_right tag] at u
    obtain ⟨v,r⟩ := Bool.and_eq_true_iff.mp u
    have a := portion k v
    split
    · rename_i b;rw [ite_eq_left b] at r
      exact hold k a b r
    · rename_i b;rw [ite_eq_right b] at r
      exact sale k s (by omega) a r

theorem ordinary_valid {z : Chart} {m : List Code} (k : Within t p X) (s : Situation p h X w)
    (need : h ≤ p) (ok : ordinary i t z m=true) : Enabled i m p h X w := by
  obtain ⟨u,r⟩ := Bool.and_eq_true_iff.mp ok
  have safe := fun c b => line_valid k s (List.all_eq_true.mp u c b)
  refine ⟨fun c b => (safe c b).1,?_⟩
  apply Classical.byContradiction;intro f
  apply Chart.separates s need k r
  intro j a
  obtain ⟨c,y,rfl⟩ := List.mem_map.mp a
  apply (safe c y).2
  have e : ¬guarantee i p h X<c.value p h X w := fun x => f ⟨c,y,x⟩
  grind

end OnlineRTSP.Enclose
