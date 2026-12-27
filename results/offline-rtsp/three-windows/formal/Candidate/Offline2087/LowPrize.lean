import Candidate.Offline2087.EndpointLo
namespace Offline2087.Growth.Instance
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} [DecidableEq V] {i : Instance V}

omit [DecidableEq V] in
theorem degree_zero {C : Side V} {g : Graph V} (h : degree g C ≤ 0) :
    ConstantOn C g := by
  intro e k
  have t := member_le (l:=g) (fun v _ => bit_nn (crosses C v)) k
  change Quota.bit (crosses C e) ≤ degree g C at t
  by_cases eq : C e.1=C e.2
  · exact eq
  have x : Quota.bit (crosses C e)=1 := by
    have d : crosses C e=true := by unfold crosses;grind
    rw [d];rfl
  rw [x] at t;grind

theorem low_outcome (a : i.Input) (small : i.Small) :
    ∀ v ∈ vertices i.run.read.out, v=i.root := by
  let q := i.run.read
  let rest := (i.vs.erase i.root).map single
  let awake := [single i.root]
  have perm : (singles i.vs).Perm ((awake++rest)++[]) := by
    rw [List.append_nil];exact (List.perm_cons_erase (a.full i.root)).map single
  have covered := (single_partition a.full a.unique).perm perm
  have stable := (outcome a).pruned (done a).1.dual
  have yes (C) (m : C ∈ rest) : C ∈ q.asleep := by
    obtain ⟨v,u,rfl⟩ := List.mem_map.mp m
    have ne : v≠i.root := by
      intro e;subst v;exact List.Nodup.not_mem_erase a.unique u
    exact initial_stops a small v ne
  have k (C) (m : C ∈ rest) : 2*live i.vs (absent i.root q.out) C ≤ degree q.out C :=
    stable_low stable.rooted ((outcome a).closed _ (yes _ m)).1 (stable.stable _ (yes _ m)) _
  have rank (C) (m : C ∈ (awake++rest)++[]) : PackedRank i.vs q.bought C :=
    Rat.le_trans ((initial a.full a.unique).dense _ (perm.mem_iff.mpr m))
      (Rat.add_le_add_right.mpr (by
        change (0:Rat) ≤ internal q.bought C
        exact nn_sum fun _ _ => bit_nn _))
  have l := quotient_degree (covered.count i.vs)
    (fun _ _ => ⟨a.full _,a.full _⟩) q.sub.subset
    (outcome a).nd rank (seenGraph q.out i.root)
    ⟨i.root,a.full _,by simp [absent]⟩ (outcome a).sparse
  have r := sumOn_mono rest k
  rw [sum_left] at r
  simp only [List.append_nil,sum_append] at l
  change degree q.out (single i.root)+0+sumOn rest (degree q.out)+2*1 ≤
    2*(live i.vs (absent i.root q.out) (single i.root)+0+sumOn rest (live i.vs (absent i.root q.out))) at l
  have cut : ConstantOn (single i.root) q.out :=
    degree_zero (by
      have h : live i.vs (absent i.root q.out) (single i.root) ≤ 1 := by unfold live;split <;> grind
      grind)
  intro v m
  have u := constant_of_attached stable.rooted (fun x h => by
    obtain rfl := List.mem_singleton.mp h;exact decide_eq_true rfl) cut v m
  exact of_decide_eq_true u

theorem low_trial (a : i.Input) (small : i.Small) (zero : i.p i.root=0) :
    prize i.vs i.p i.root i.run.read.out=0 := by
  unfold prize gain;apply Eq.trans _ (all_zero i.vs);apply sumOn_congr;intro v _
  split
  · next m =>
    have e : v=i.root := (List.mem_cons.mp m).elim id (low_outcome a small _)
    rw [e,zero]
  · rfl
end Offline2087.Growth.Instance
