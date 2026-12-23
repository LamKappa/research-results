import Candidate.DeletionPrice
namespace OnlineRTSP.Geo
open Network Deterministic
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {raw path k : List V} {J : Nat} {rate : Rat}

variable {rule : Ball V → List V × List V} {B : Rat}

variable {j : Drive.Journal V} {c : Cell}


def revisits (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (H done : List V) := keepVisited o H (activePoints d pool se t o done)

def secondPass (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (o : V)
    (path done : List V) (q : Rat) (J : Nat) :=
  reconnect d (revisits d pool se t o (firstSites o q path) done) o path J

theorem in_path (o : V) (q : Rat) (path X : List V) :
    keepVisited o (firstSites o q path) X ⊆ o::path := by
  intro y m
  rcases (visited_iff.mp m).2 with rfl|t
  · exact .head _
  · unfold firstSites at t;split at t
    · contradiction
    · exact t

theorem second_price (h : Geometry d pool o se s t (2*sparseFactor J))
    (path done : List V) (q : Rat) :
    let S := secondPass d pool se t o path done q J
    let X := revisits d pool se t o (firstSites o q path) done
    Near d X o S ∧ via d o o S ≤ via d o o path := by
  obtain ⟨nd,home,sub⟩ := cut_set h done (firstSites o q path)
  obtain ⟨m,b⟩ := restrict_path home nd (in_path o q path _) d
  have v := h.near_subset sub nd home
  let X := keepVisited o (firstSites o q path) (activePoints d pool se t o done)
  let a := recordFirst (X.erase o) path
  let z := Route.nearOrder d X o (method J)
  change Near d X o (if via d o o a ≤ via d o o z then a else z) ∧
    via d o o (if via d o o a ≤ via d o o z then a else z) ≤ via d o o path
  split
  · rename_i e
    exact ⟨⟨m,fun _ a => Rat.le_trans e (v.2 _ a)⟩,b⟩
  · rename_i e
    have flip (a c : Rat) : ¬a ≤ c → c ≤ a := by grind
    exact ⟨v,Rat.le_trans (flip _ _ e) b⟩

theorem full_kept (near : Near d (backbone d pool se t o) o line)
    (done : List V) :
    revisits d pool se t o (o::line) done=activePoints d pool se t o done := by
  apply List.filter_eq_self.mpr
  intro x m
  have seen := near.1.symm.subset (active_subset d pool se t o done m)
  simp [seen]

theorem all_miss (near : Near d (backbone d pool se t o) o line)
    (h : Geometry d pool o se s t K) :
    notVisited d pool se t o (o::line)=0 := by
  unfold notVisited
  conv => rhs;rw [←all_zero (labelList se t)]
  exact sumOn_congr _ (fun _ m => ite_eq_left (near.1.symm.subset (h.assembly.on_back m)))

theorem miss_price (h : Geometry d pool o se s t K)
    (m : SweepRoute d (backbone d pool se t o) o (face d pool se t) q rate C line path)
    (zero : q=0 → rate=0) :
    via d o o (firstSites o q path)+rate*notVisited d pool se t o (firstSites o q path) ≤
      via d o o line := by
  rw [m.listed.2.2]
  have b := m.price
  rw [omitted_total h] at b
  unfold firstSites;split
  · rename_i t
    rw [zero t,Rat.zero_mul] at b ⊢;exact b
  · exact b

end OnlineRTSP.Geo
