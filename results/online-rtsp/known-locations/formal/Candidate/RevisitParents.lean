import Candidate.TreeDirections
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}


structure Rest (o : V) (pool live left : List V) : Prop where
  full : ∀ v, v ∈ pool
  distinct : pool.Nodup
  center : o ∈ live
  unique : live.Nodup
  simple : left.Nodup
  apart : o ∉ left
  jobs : live ⊆ o::left

def targets (kind : Bool) (pool live late : List V) :=
  if kind then live else pool.filter (fun x => decide (x ∈ live) || decide (x ∈ late))

def starts (kind : Bool) (o : V) (live late : List V) :=
  if kind then o::(late.filter (fun x => decide (x ∈ live))) else o::late

def parents (g : Graph V) (early : List V) := g.filter (fun e => decide (e.2 ∈ early))

def saved (d : Space V) (g : Graph V) (early : List V) := sumOn (parents g early) (fare d)

def repairTree (d : Space V) (kind : Bool) (o : V) (pool live late : List V) :=
  rootedForest (targets kind pool live late) (starts kind o live late) o (fare d)

theorem chosen_target (u : Rest o pool live left) :
    x ∈ targets kind pool live late ↔ x ∈ live ∨ (kind=false ∧ x ∈ late) := by
  cases kind <;> simp [targets,u.full]

theorem start_iff : x ∈ starts kind o live late ↔
    x=o ∨ (x ∈ late ∧ (kind=false ∨ x ∈ live)) := by
  cases kind <;> simp [starts]

theorem Rest.targets_data (u : Rest o pool live left) (kind : Bool) (late : List V) :
    (targets kind pool live late).Nodup ∧ o ∈ starts kind o live late ∧
    starts kind o live late ⊆ targets kind pool live late := by
  refine ⟨?_,start_iff.mpr (.inl rfl),?_⟩
  · cases kind
    · exact u.distinct.filter _
    · exact u.unique
  · intro x m
    rw [chosen_target u]
    rcases start_iff.mp m with eq|k
    · exact .inl (eq.symm ▸ u.center)
    · grind

theorem Outwards.unbought (u : Rest o pool live left) (z : Outwards live [o] g)
    (split0 : (early++late).Perm left) (kind : Bool) :
    let H := parents g early
    Local (targets kind pool live late) H ∧
      Covers (targets kind pool live late) (starts kind o live late) H := by
  refine ⟨?_,?_⟩
  · intro e m
    have v := z.localEdges e (List.mem_filter.mp m).1
    exact ⟨(chosen_target u).mpr (.inl v.1),(chosen_target u).mpr (.inl v.2)⟩
  · intro c roots edges
    have rootSet : ∀ v ∈ o::late, v ∈ live → c v=true := by
      intro v m j
      rcases List.mem_cons.mp m with eq|t
      · exact roots _ (start_iff.mpr (.inl eq))
      · exact roots _ (start_iff.mpr (.inr ⟨t,.inr j⟩))
    have live0 : Branch.Closed g c := by
      intro e inGraph p
      have t := (z.localEdges e inGraph).2
      rcases List.mem_cons.mp (u.jobs t) with eq|m
      · exact rootSet _ (List.mem_cons.mpr (.inl eq)) t
      rcases List.mem_append.mp (split0.symm.subset m) with k|k
      · exact (edges e (List.mem_filter.mpr ⟨inGraph,decide_eq_true k⟩)).symm.trans p
      · exact rootSet _ (.tail _ k) t
    intro x m
    rcases (chosen_target u).mp m with a|⟨b,d⟩
    · exact z.reached x a c (fun _ k => roots _ (start_iff.mpr (.inl (List.mem_singleton.mp k)))) live0
    · exact roots _ (start_iff.mpr (.inr ⟨d,.inl b⟩))

theorem compared (u : Rest o pool live left) (z : Outwards live [o] g)
    (split0 : (early++late).Perm left) (d : Space V) (kind : Bool) :
    let tree := repairTree d kind o pool live late
    Local (targets kind pool live late) tree ∧
    Covers (targets kind pool live late) (starts kind o live late) tree ∧
    sumOn tree (fare d) ≤ saved d g early := by
  obtain ⟨n,r,s⟩ := u.targets_data kind late
  obtain ⟨a,b⟩ := z.unbought u split0 kind
  obtain ⟨k,_,t⟩ := rooted_spans r s n (fare d)
  exact ⟨k,t,tree_minimal r s n a b (fun _ _ => d.pos ..)⟩

end OnlineRTSP.Refill
