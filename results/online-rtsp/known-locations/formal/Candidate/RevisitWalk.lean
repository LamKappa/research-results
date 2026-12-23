import Candidate.RevisitParents
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}


def adjustment (kind : Bool) (y W : Rat) := if kind then y+W/2 else 2*y

def patch (d : Space V) (kind : Bool) (o : V) (pool live late : List V) :=
  let g := repairTree d kind o pool live late
  if kind then g++minimumPairs pool live o d g else g++g

theorem corrected (u : Rest o pool live left) (z : Outwards live [o] g)
    (split0 : (early++late).Perm left) (d : Space V) (kind : Bool) :
    let k := patch d kind o pool live late
    even k ∧ Covers (targets kind pool live late) (starts kind o live late) k ∧
    sumOn k (fare d) ≤ adjustment kind (saved d g early) (Price.mu pool live d) := by
  obtain ⟨loc,cover,cost⟩ := compared u z split0 d kind
  dsimp only [patch]
  cases kind with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨fun x => by rw [odd_join];simp,covered_union cover,?_⟩
    rw [sum_append];change _ ≤ 2*saved d g early;grind
  | true =>
    simp only [ite_true]
    have data := Price.prices_for_repair u.full u.distinct u.unique u.center d
      (show Local live (repairTree d true o pool live late) from loc)
    rw [Stored.pairs_eq pool u.full] at data
    refine ⟨fun x => by rw [odd_join,pairing_parity data.1];simp,covered_union cover,?_⟩
    rw [sum_append];exact Rat.le_trans (Rat.add_le_add_right.mpr cost) (Rat.add_le_add_left.mpr data.2)

def whole (o : V) (late : List V) (g : Graph V) := moves o (late++[o])++g

theorem entire (u : Rest o pool live left) (cover : Covers (targets kind pool live late)
    (starts kind o live late) g) :
    Covers (live++late) [o] (whole o late g) := by
  intro f start all
  obtain ⟨a,b⟩ := (constant_join ..).mp all
  have h (y) (m : y ∈ o::late) : f y=true :=
    ((unchanged _ a).2 y (List.mem_append_left [o] m)).trans (start _ (.head _))
  have seed : ∀ y ∈ starts kind o live late, f y=true := by
    intro y m
    rcases start_iff.mp m with rfl|t
    · exact h _ (.head _)
    · exact h _ (.tail _ t.1)
  intro y m;rcases List.mem_append.mp m with k|k
  · exact cover f seed b y ((chosen_target u).mpr (.inl k))
  · exact h y (.tail _ k)

def journey (d : Space V) (kind : Bool) (o : V) (pool live late : List V) :=
  pathOf o (whole o late (patch d kind o pool live late))

theorem walking (u : Rest o pool live left) (z : Outwards live [o] g)
    (split0 : (early++late).Perm left) (d : Space V) (kind : Bool) :
    let path := journey d kind o pool live late
    live++late ⊆ o::path ∧ via d o o path ≤ via d o o late+
      adjustment kind (saved d g early) (Price.mu pool live d) := by
  let h := patch d kind o pool live late
  let k := whole o late h
  obtain ⟨eq,cover,cost⟩ := corrected u z split0 d kind
  have par : even k := Excursion.joined_even (Excursion.circuit_even _ _) eq
  have record := runs_trace (even_loop o par) (Nat.le_refl _)
  refine ⟨Excursion.targets_seen record (entire u cover),?_⟩
  have lim := Excursion.reserve_only par d o []
  change via d o o (journey d kind o pool live late) ≤ sumOn k (fare d) at lim
  unfold k whole at lim;rw [sum_append] at lim
  exact Rat.le_trans lim (Rat.add_le_add_left.mpr cost)
end OnlineRTSP.Refill
