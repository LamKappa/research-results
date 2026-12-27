import Candidate.StaticBits

/-! §4.1 and Appendix C. A rational odd-cut payment split over arbitrary
physical copies pays for the implemented single minimum matching. -/
namespace Offline2087.Payment
open OnlineRTSP OnlineRTSP.Network

abbrev Atom (V : Type) := Edge V × Rat
abbrev Fund (V : Type) := List (Atom V)
variable {V : Type}

def crosses (S : V → Bool) (e : Edge V) := S e.1 ^^ S e.2
def cash (S : V → Bool) (a : Atom V) := if crosses S a.1 then a.2 else 0
def mass (S : V → Bool) (l : Fund V) := sumOn l (cash S)
def price (d : Space V) (l : Fund V) := sumOn l (fun a => a.2 * fare d a.1)
def funded (l : Fund V) := ∀ a ∈ l, 0 ≤ a.2
def demand (g : Graph V) (r : V) : Join.Instance V (Atom V) := ⟨Prod.fst, incidence g ++ [r,r]⟩

theorem onMask (g : Graph V) (r : V) (S : V → Bool) :
    Join.rhs (demand g r) S = flips S g := by
  change Join.rhs (repairing g r r) S = _
  rw [odd_side];simp

theorem feasible {l : Fund V} {g : Graph V} (r : V) (n : funded l)
    (cross : ∀ S, flips S g=true → 1 ≤ mass S l) :
    Join.Feasible (Flow.reindex (demand g r) l) (Flow.names l)
      (Flow.indexWeights l Prod.snd) := by
  refine ⟨fun i _ => n _ (List.get_mem ..), ?_⟩
  intro S h
  change Join.rhs (demand g r) S=true at h
  rw [onMask] at h
  have eq := Flow.cost_names (demand g r) l Prod.snd S
  have ge := cross S h
  change 1 ≤ Cut.cost (Flow.reindex (demand g r) l) _ (Flow.indexWeights l Prod.snd) S
  rw [eq];exact ge

variable [DecidableEq V] {pool vs : List V} {l : Fund V} {g : Graph V}

/-- Multiple copies of the same ordered edge are kept separate up to this
point. Incidence and costs are both pushed through the same index map. -/
theorem to_join (d : Space V) (r : V) (all : ∀ i, i ∈ pool) (nd : pool.Nodup)
    (n : funded l) (cross : ∀ S, flips S g=true → 1 ≤ mass S l) :
    ∃ a : Graph V, (∀ i, odd i a = odd i g) ∧ sumOn a (fare d) ≤ price d l := by
  let atI := fun i : Fin l.length => (l.get i).1
  let w := fun i => fare d (atI i)
  obtain ⟨f,v,c⟩ := Join.joins_below (w:=w) all nd (List.nodup_finRange _)
    (feasible r n cross) (fun i _ => d.pos ..)
  let u := (Flow.names l).filter f
  refine ⟨u.map atI,?_,?_⟩
  · apply join_has_pair (r:=r)
    intro S
    rw [Join.toggle_map]
    exact Join.recover_list v S
  · have p : price d l = Join.weight (Flow.names l) (Flow.indexWeights l Prod.snd) w := by
      have a := sum_map (Flow.names l) l.get (fun z => z.2 * fare d z.1)
      rw [Flow.named] at a
      exact a
    rw [sum_map,p]
    exact c

theorem actual (d : Space V) (r : V) (all : ∀ i, i ∈ pool) (nd : pool.Nodup)
    (distinct : vs.Nodup) (loc : Local vs g)
    (n : funded l) (cross : ∀ S, flips S g=true → 1 ≤ mass S l) :
    Pairing g (minimumPairs pool vs r d g) ∧
    parity (g++minimumPairs pool vs r d g) r r ∧
    sumOn (minimumPairs pool vs r d g) (fare d) ≤ price d l := by
  obtain ⟨q,h⟩ := minimum_pairs d r all nd distinct loc
  obtain ⟨a,eq,c⟩ := to_join d r all nd n cross
  obtain ⟨b,p,v⟩ := match_from_edges d a
  have bg : Pairing g b := ⟨p.1,fun i => by rw [p.2,eq]⟩
  refine ⟨q,?_,Rat.le_trans (h b bg) (Rat.le_trans v c)⟩
  intro i
  rw [odd_join,pairing_parity q]
  simp [endsOdd]

end Offline2087.Payment
