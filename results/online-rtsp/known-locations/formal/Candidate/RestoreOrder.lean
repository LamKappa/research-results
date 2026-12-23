import Candidate.RevisitWalk
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}


def aboard (live early : List V) :=
  early.filter (fun v => decide (v ∉ live))

def awaiting (live left early : List V) :=
  left.filter (fun v => decide (v ∉ aboard live early))

def retain (d : Space V) (kind : Bool) (o : V) (pool live left early late : List V) :=
  recordFirst (awaiting live left early) (journey d kind o pool live late)

theorem aboard_iff : x ∈ aboard live early ↔ x ∈ early ∧ x ∉ live := by simp [aboard]
theorem awaiting_iff : x ∈ awaiting live left early ↔ x ∈ left ∧ x ∉ aboard live early := by
  simp [awaiting]

theorem holder (u : Rest o pool live left) (split0 : (early++late).Perm left) :
    awaiting live left early ⊆ live++late ∧ o ∉ awaiting live left early ∧
    (aboard live early++awaiting live left early).Perm left := by
  have n := split0.symm.nodup u.simple
  have b := (List.nodup_append.mp n).1.filter (fun v => decide (v ∉ live))
  have m : (aboard live early++awaiting live left early).Nodup := by
    refine List.nodup_append.mpr ⟨b,u.simple.filter _,?_⟩
    intro v a w c e;exact (awaiting_iff.mp c).2 (e ▸ a)
  refine ⟨?_,fun z => u.apart (awaiting_iff.mp z).1,?_⟩
  · intro v p
    obtain ⟨k,miss⟩ := awaiting_iff.mp p
    rcases List.mem_append.mp (split0.symm.subset k) with e|e
    · exact List.mem_append_left _ (Classical.byContradiction (fun z => miss (aboard_iff.mpr ⟨e,z⟩)))
    · exact List.mem_append_right _ e
  · apply (List.perm_ext_iff_of_nodup m u.simple).mpr
    intro v;rw [List.mem_append,awaiting_iff]
    exact ⟨fun q => q.elim (fun a => split0.subset (List.mem_append_left _ (aboard_iff.mp a).1))
      And.left,fun k => by by_cases a : v ∈ aboard live early <;> grind⟩

theorem retained (u : Rest o pool live left) (z : Outwards live [o] g)
    (split0 : (early++late).Perm left) (d : Space V) (kind : Bool) :
    let path := retain d kind o pool live left early late
    (aboard live early++path).Perm left ∧
    via d o o path ≤ via d o o late+adjustment kind (saved d g early) (Price.mu pool live d) := by
  obtain ⟨support,away,part⟩ := holder u split0
  obtain ⟨seen,price⟩ := walking u z split0 d kind
  let targets := awaiting live left early
  let path := journey d kind o pool live late
  have sub : targets ⊆ path := by
    intro x p
    exact (List.mem_cons.mp (seen (support p))).resolve_left (fun e => away (e ▸ p))
  have n : targets.Nodup := u.simple.filter _
  obtain ⟨e,b,c⟩ := first_record n path
  have perm : (recordFirst targets path).Perm targets := (List.perm_ext_iff_of_nodup b n).mpr
    (fun x => ⟨fun k => ((c x).mp k).1,fun k => (c x).mpr ⟨k,sub k⟩⟩)
  exact ⟨(perm.append_left _).trans part,Rat.le_trans (via_subsequence d o o e) price⟩

end OnlineRTSP.Refill
