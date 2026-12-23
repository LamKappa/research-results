import Candidate.Directed
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V]

def unreachable (vs : List V) (g : Graph V) (roots : List V) :=
  vs.filter (fun i => decide (i ∉ reach vs g roots))

def ancestors (vs : List V) (g : Graph V) (x : V) :=
  vs.filter (fun i => decide (x ∈ reach vs g [i]))

def priority (vs : List V) (g : Graph V) (x : V) := ((ancestors vs g x).length : Rat)
def block (vs : List V) (g : Graph V) (roots : List V) (o : V) :=
  ancestors vs g (Geo.least (priority vs g) o (unreachable vs g roots))

theorem absent (loc : Local vs g) : x ∈ unreachable vs g roots ↔ x ∈ vs ∧ ¬Found g roots x := by
  simp only [unreachable,List.mem_filter,decide_eq_true_eq,reach_iff loc]

theorem before_iff (loc : Local vs g) : y ∈ ancestors vs g x ↔ y ∈ vs ∧ Found g [y] x := by
  simp only [ancestors,List.mem_filter,decide_eq_true_eq,reach_iff loc]

def entering (u : List V) (e : Edge V) := decide (e.1 ∉ u) && decide (e.2 ∈ u)

theorem enters : entering u e=true ↔ e.1 ∉ u ∧ e.2 ∈ u := by simp [entering]

structure SourcePart (vs : List V) (g : Graph V) (roots u : List V) : Prop where
  inside : u ⊆ vs
  hits : ∃ v, v ∈ u
  fresh : ∀ v ∈ u, v ∉ roots
  strong : ∀ a ∈ u, ∀ b ∈ u, Found g [a] b
  sealed : ∀ e ∈ g, entering u e=false

theorem chain_back (loc : Local vs g) (m : y ∈ ancestors vs g x) :
    ancestors vs g y ⊆ ancestors vs g x := by
  intro v k
  have e := (before_iff loc).mp k
  exact (before_iff loc).mpr ⟨e.1,e.2.via ((before_iff loc).mp m).2⟩

theorem match_back (loc : Local vs g) (p : x ∈ vs) (m : y ∈ ancestors vs g x)
    (q : priority vs g x ≤ priority vs g y) : Found g [x] y := by
  apply Classical.byContradiction;intro no
  have z := Join.strict_progress (m:=vs)
    (fun i => decide (x ∈ reach vs g [i])) (fun i => decide (y ∈ reach vs g [i]))
    (by
      intro i a b
      exact (List.mem_filter.mp (chain_back loc m (List.mem_filter.mpr ⟨a,b⟩))).2)
    p (decide_eq_true ((reach_iff loc).mpr (own g (.head _))))
    (by simp [reach_iff loc,no])
  exact (Nat.not_lt_of_le (Rat.natCast_le_natCast.mp q)) z

theorem find_block (loc : Local vs g) (need : (unreachable vs g roots).isEmpty=false) (o : V) :
    SourcePart vs g roots (block vs g roots o) := by
  let x := Geo.least (priority vs g) o (unreachable vs g roots)
  have m : x ∈ unreachable vs g roots := Geo.least_mem _ _ need
  have ⟨p,no⟩ := (absent loc).mp m
  have missed (y) (a : y ∈ ancestors vs g x) : ¬Found g roots y :=
    fun z => no (z.via ((before_iff loc).mp a).2)
  refine ⟨fun _ a => ((before_iff loc).mp a).1,
    ⟨x,(before_iff loc).mpr ⟨p,own _ (.head _)⟩⟩,
    fun y a v => missed y a (own _ v),?_,?_⟩
  · intro a i b j
    have n := (absent loc (roots:=roots)).mpr ⟨((before_iff loc).mp j).1,missed b j⟩
    have c : priority vs g x ≤ priority vs g b := Geo.least_le _ _ n
    exact ((before_iff loc).mp i).2.via (match_back loc p j c)
  · intro e r
    apply Bool.eq_false_iff.mpr
    intro a
    obtain ⟨v,b⟩ := enters.mp a
    have z : Found g [e.1] e.2 := (own g (.head _)).step r
    exact v ((before_iff loc).mpr ⟨(loc _ r).1,z.via ((before_iff loc).mp b).2⟩)

end OnlineRTSP.Branch
