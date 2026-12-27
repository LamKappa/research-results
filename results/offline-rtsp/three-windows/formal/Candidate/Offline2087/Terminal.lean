import Candidate.Offline2087.Progress
namespace Offline2087.Growth.Instance
open OnlineRTSP OnlineRTSP.Network Payment Quota
open OnlineRTSP.Bit (repeatN)

variable {V : Type} {i : Instance V} {s : State V}

theorem finished_free (t : i.Accurate s) (done : finished s) :
    i.events s=[] := by
  suffices ∀ a, a ∈ i.events s → False by
    cases e : i.events s with
    | nil => rfl
    | cons a l => exact False.elim (this a (by rw [e];exact .head _))
  intro a m
  rcases List.mem_append.mp m with u|u
  · obtain ⟨e,_,k,_⟩ := (links_iff ..).mp u
    exact done e (speed_open (fun _ m => (List.mem_filter.mp m).1) k)
  · obtain ⟨C,m,r,_⟩ := (stops_iff ..).mp u
    have k := (List.mem_filter.mp m).1
    obtain ⟨v,x⟩ := t.parts.parts.nonempty _ k
    exact done (i.root,v) ⟨C,k,by simp [crosses,r,x]⟩

theorem idle (t : i.Accurate s) (done : finished s) : i.dt s=0 := by
  rw [dt,winner,finished_free t done];rfl

theorem carry {z : List (Lot V)} {p : V → Rat} {lam : Rat}
    {X : Side V} {o v : V} {vs : List V}
    (valid : Budget vs o z p lam) (c : compatible z X)
    (r : X o=true) (k : X v=false) :
    homeAmount o z ≤ Quota.load z (o,v) := by
  apply sumOn_mono
  intro u m
  have n := valid.nn _ m
  have x := (c u m).2
  by_cases t : u.side o=true
  · have f : u.side v=false := by
      rcases x with h|h
      · have := h v;grind
      · have := h o t;grind
    simp only [useOn,crosses,t,f];exact Rat.le_refl
  · unfold useOn;split <;> split <;> grind

theorem root_bound (a : i.Input) (t : i.Accurate s) {D : Rat}
    (fees : ∀ e, i.c e ≤ D) (prior : homeAmount i.root s.dual ≤ D) :
    homeAmount i.root (i.step s).dual ≤ D := by
  by_cases h : finished s
  · rw [step_dual,homeAmount,sum_append,piece,idle t h]
    have z : sumOn (Segment.mk (i.active s) 0).lots
        (fun q => if q.side i.root then q.amount else 0) = 0 := by
      rw [Segment.lots,sum_map]
      simp only [ite_self,all_zero]
    rw [z,Rat.zero_add];exact prior
  · obtain ⟨v,k⟩ := rootCross t h
    obtain ⟨C,m,r⟩ := t.parts.parts.find i.root
    have f : C v=false := by
      obtain ⟨P,u,l⟩ := speed_open (a:=s.groups) (fun _ m => (List.mem_filter.mp m).1) k
      by_cases z : C v=true
      · have e := t.parts.parts.eq u m (v:=v)
        have b := t.parts.parts.eq u m (v:=i.root)
        change (P i.root ^^ P v)=true at l
        by_cases q : P i.root=true
        · have l₀ := b q r
          rw [l₀,r,z] at l;contradiction
        · have a₀ : P v=true := by grind
          have l₀ := e a₀ z
          rw [l₀,r,z] at l;contradiction
      · grind
    obtain ⟨b,c,_⟩ := growth_budget a t
    exact Rat.le_trans (carry b (c C m) r f) (Rat.le_trans (price_safe a t _) (fees _))

def Audit (vs : List V) (s : State V) :=
  ∀ x ∈ s.log, ∃ q, q ⊆ s.asleep ∧ Snapshot vs s.bought x.active q

theorem subsequence (i : Instance V) (s : State V) : s.bought ⊆ (i.step s).bought := by
  intro e m;unfold step;dsimp only;split
  · exact m
  · exact .tail _ m

theorem audit_step (t : i.Accurate s) (seen : Audit i.vs s) : Audit i.vs (i.step s) := by
  have log : (i.step s).log=i.piece s::s.log := by unfold step;dsimp only;split <;> rfl
  have past : (i.step s).asleep=i.inactive s++s.asleep := by unfold step;dsimp only;split <;> rfl
  have increase (C : Side V) (h : PackedRank i.vs s.bought C) :
      PackedRank i.vs (i.step s).bought C :=
    Rat.le_trans h (Rat.add_le_add_right.mpr (internal_le (subsequence i s) t.parts.nodup C))
  intro x m;rw [log] at m
  rcases List.mem_cons.mp m with rfl|k
  · have perm : (i.active s++i.inactive s).Perm s.groups := List.filter_append_perm .. 
    refine ⟨i.inactive s,fun _ v => by rw [past];exact List.mem_append_left _ v,?_,?_⟩
    · exact (t.parts.parts.perm perm.symm).count _
    · intro C m;exact increase C (t.parts.dense _ (perm.mem_iff.mp m))
  · obtain ⟨q,u,v⟩ := seen x k
    refine ⟨q,fun _ m => by rw [past];exact List.mem_append_right _ (u m),v.partitioned,?_⟩
    exact fun C m => increase C (v.solid _ m)

variable [DecidableEq V]

theorem history_properties (a : i.Input) {D : Rat} (charges : ∀ e, i.c e ≤ D)
    (n : Nat) :
    let r := repeatN i.step (empty i.vs) n
    Audit i.vs r ∧ homeAmount i.root r.dual ≤ D ∧ ∀ x ∈ r.log, 0 ≤ x.dt := by
  induction n with
  | zero =>
    exact ⟨fun _ h => False.elim (by contradiction),
      Rat.le_trans (a.fees _) (charges (i.root,i.root)),fun _ h => False.elim (by contradiction)⟩
  | succ n ih =>
    have k := run_state a (initial_accurate a) n
    obtain ⟨u,v,w⟩ := ih
    rw [repeatN]
    refine ⟨audit_step k u, root_bound a k charges v,?_⟩
    intro x m
    have t (s) : (i.step s).log=i.piece s::s.log := by unfold step;dsimp only;split <;> rfl
    rw [t] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact duration k
    · exact w _ m

theorem outcome (a : i.Input) :
    Limit i.vs i.root i.p i.run.dual i.c i.lam i.run.read := by
  obtain ⟨h,e⟩ := done a
  exact ⟨completed h.parts e _ _,h.tight,h.closed⟩

end Offline2087.Growth.Instance
