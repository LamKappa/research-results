import Candidate.SingleRepair
namespace OnlineRTSP.Excursion
open Network
variable {V : Type} [DecidableEq V] {pool vs marks need later kept rest : List V}
    {d : Space V} {o x y : V} {g h k : Graph V} {a b : Trip V}

variable {fixed nodes : List V}

variable {roads : List V × List V} {pending : V → Bool}

def now (pending : V → Bool) (road : List V) (x : V) :=
  !pending x && decide (x ∈ road)

def cleanUp (need : List V) (pending : V → Bool) (roads : List V × List V) :=
  let inFirst := now pending roads.1
  (recordFirst (need.filter inFirst) roads.1,
   recordFirst (need.filter (fun x => !(inFirst x))) roads.2)

structure Duties (need : List V) (pending : V → Bool) (v : List V × List V) : Prop where
  partition : (v.1++v.2).Perm need
  early : ∀ x ∈ v.1, pending x=false

theorem now_iff {x : V} : now pending marks x=true ↔ pending x=false ∧ x ∈ marks := by
  simp [now]

omit [DecidableEq V] in
theorem Duties.wait (h : Duties need pending roads) (m : x ∈ need) (p : pending x=true) :
    x ∈ roads.2 := (List.mem_append.mp (h.partition.symm.subset m)).resolve_left
      (fun k => by have := h.early _ k;grind)

theorem clean_partition (nd : need.Nodup) (away : o ∉ need)
    (paths : Rides vs need (need.filter pending) o roads) :
    Duties need pending (cleanUp need pending roads) ∧
    ∀ x ∈ need, pending x=false → x ∈ roads.1 → x ∈ (cleanUp need pending roads).1 := by
  let p := now pending roads.1
  have f := first_record (nd.filter p) roads.1
  have g := first_record (nd.filter (fun x => !(p x))) roads.2
  have ea (y : V) : y ∈ (cleanUp need pending roads).1 ↔ y ∈ need ∧ p y=true := by
    dsimp only [cleanUp];rw [f.2.2,List.mem_filter]
    exact ⟨And.left,fun t => ⟨t,(now_iff.mp t.2).2⟩⟩
  have eb (y : V) : y ∈ (cleanUp need pending roads).2 ↔ y ∈ need ∧ p y=false := by
    dsimp only [cleanUp];rw [g.2.2,List.mem_filter];simp only [Bool.not_eq_true']
    refine ⟨And.left,fun q => ⟨q,?_⟩⟩
    have e : y≠o := fun z => away (z ▸ q.1)
    by_cases u : pending y=true
    · exact (List.mem_cons.mp (paths.main (List.mem_filter.mpr ⟨q.1,u⟩))).resolve_left e
    · rcases paths.visits y q.1 with l|r
      · have z := (List.mem_cons.mp l).resolve_left e
        have yes : p y=true := now_iff.mpr ⟨Bool.eq_false_iff.mpr u,z⟩
        have := q.2;grind
      · exact (List.mem_cons.mp r).resolve_left e
  refine ⟨⟨?_,fun x m => (now_iff.mp ((ea x).mp m).2).1⟩,?_⟩
  · have distinct : ((cleanUp need pending roads).1++(cleanUp need pending roads).2).Nodup := by
      refine List.nodup_append.mpr ⟨f.2.1,g.2.1,?_⟩
      intro x m y n e
      have q := ((ea x).mp m).2
      have t := ((eb y).mp n).2
      grind
    apply (List.perm_ext_iff_of_nodup distinct nd).mpr
    intro x;rw [List.mem_append,ea,eb];grind
  · exact fun x m t z => (ea x).mpr ⟨m,now_iff.mpr ⟨t,z⟩⟩

theorem clean_cost (d : Space V) (need : List V) (pending : V → Bool)
    (roads : List V × List V) (o : V) :
    total d o (cleanUp need pending roads) ≤ total d o roads :=
  Rat.le_trans (Rat.add_le_add_right.mpr (via_subsequence _ _ _ (Bit.keptList _ _)))
    (Rat.add_le_add_left.mpr (via_subsequence _ _ _ (Bit.keptList _ _)))

end OnlineRTSP.Excursion
