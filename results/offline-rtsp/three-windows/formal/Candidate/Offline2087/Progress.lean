import Candidate.Offline2087.Invariant

namespace Offline2087.Growth.Instance
open OnlineRTSP OnlineRTSP.Network Payment Quota
open OnlineRTSP.Bit (repeatN)
variable {V : Type} {i : Instance V} {s : State V} {C : Side V}

def finished (s : State V) := ∀ e, ¬openEdge s.groups e

def potential (i : Instance V) (s : State V) := 2*s.groups.length + (i.active s).length

theorem rootCross (h : i.Accurate s) (t : ¬ finished s) :
    ∃ v, 0 < i.rate s (i.root,v) := by
  obtain ⟨D,m,k⟩ := h.parts.parts.find i.root
  have e : ∃ v, D v=false := by
    apply Classical.byContradiction;intro q
    have all (v : V) : D v=true := by cases b : D v;exact False.elim (q ⟨v,b⟩);rfl
    apply t;intro e w
    obtain ⟨X,z,v⟩ := w
    obtain ⟨u,b⟩ := h.parts.parts.nonempty _ z
    have f := h.parts.parts.eq z m b (all _)
    subst X
    simp [crosses,all] at v
  obtain ⟨v,f⟩ := e
  have openE : openEdge (i.active s) (i.root,v) :=
    ⟨D,List.mem_filter.mpr ⟨m,by simp [burning,k]⟩,by simp [crosses,k,f]⟩
  have q : 1 ≤ i.rate s (i.root,v) := speed_lower openE
  exact ⟨v,by grind⟩

theorem events_exist (a : i.Input) (h : i.Accurate s) (t : ¬finished s) :
    i.events s≠[] := by
  obtain ⟨v,w⟩ := rootCross h t
  have m : ((some (i.root,v),i.delay s (i.root,v)) : Event V) ∈ i.events s :=
    List.mem_append_left _ ((links_iff ..).mpr
      ⟨_,in_complete.mpr ⟨a.full _,a.full _⟩,w,rfl⟩)
  intro e;rw [e] at m;contradiction

theorem nonrevival (h : i.Accurate s)
    (active : i.burning (i.step s) C=true) : i.burning s C=true := by
  have t := higher (i.active s) (i.dt s) (duration h) C i.vs s.dual
  unfold burning bank at *
  rw [step_dual] at active
  change _ ≤ debt i.vs ((i.piece s).lots++s.dual) C at t
  grind

theorem every_active (h : i.Accurate s) {l : Parts V} (p : l.Sublist s.groups) :
    (l.filter (i.burning (i.step s))).Sublist (i.active s) := by
  have k {l : Parts V} : (l.filter (i.burning (i.step s))).Sublist (l.filter (i.burning s)) := by
    induction l with
    | nil => exact .slnil
    | cons C l ih =>
      have t := nonrevival (C:=C) h
      rw [List.filter_cons,List.filter_cons]
      by_cases a : i.burning (i.step s) C=true
      · rw [ite_eq_left a,ite_eq_left (t a)];exact .cons_cons C ih
      · rw [ite_eq_right a];split
        · exact .cons C ih
        · exact ih
  exact k.trans (p.filter _)

theorem exhausted (a : i.Input) (t : i.Accurate s)
    (m : C ∈ i.active s) (r : C i.root=false) (d : i.dt s=i.bank s C) :
    i.burning (i.step s) C=false := by
  have u := (growth_budget a t).2.2 C (List.mem_filter.mp m).1
  have z : (i.active s).any (fun U => inside i.vs U C)=true :=
    List.any_eq_true.mpr ⟨C,m,(inside_full a.full C C).mpr (fun _ x => x)⟩
  rw [ite_eq_left z,d,bank] at u
  unfold burning bank;grind

theorem progress (a : i.Input) (t : i.Accurate s) (b : ¬finished s) :
    i.potential (i.step s) < i.potential s := by
  rcases winner_event i s with ⟨e,_,q,_⟩ | ⟨q,z⟩
  · obtain ⟨X,Y,l,m⟩ := t.parts.parts.split (buy q).1
    have k : (i.step s).groups = fuse s.groups e := by
      unfold step;dsimp only;rw [q]
    have w : (i.active (i.step s)).length ≤ (i.active s).length + 1 := by
      have v := (every_active t (l:=others s.groups e) List.filter_sublist).length_le
      have e' : fuse s.groups e=united (meeting s.groups e) :: others s.groups e := rfl
      unfold active at *
      rw [k,e',List.filter_cons]
      split
      · rw [List.length_cons];omega
      · omega
    have p : (i.step s).groups.length + 1=s.groups.length := by rw [k,m.length]
    unfold potential;omega
  · have eq : (i.step s).groups=s.groups := by unfold step;dsimp only;rw [q]
    have sub : (i.active (i.step s)).Sublist (i.active s) := by
      unfold active;rw [eq];exact every_active t (List.Sublist.refl _)
    have m : (i.active (i.step s)).length < (i.active s).length := by
      rcases z with v|⟨C,u,r,d⟩
      · exact False.elim (events_exist a t b v.1)
      apply Nat.lt_of_not_ge;intro h
      have cut := sub.eq_of_length_le h
      have w : C ∈ i.active (i.step s) := by rw [cut];exact u
      have e := (List.mem_filter.mp w).2
      rw [exhausted a t u r d] at e;contradiction
    unfold potential;rw [eq];omega

theorem terminal (h : finished s) (i : Instance V) : finished (i.step s) := by
  have e : (i.winner s).1=none := by
    cases q : (i.winner s).1 with
    | none => rfl
    | some u => exact False.elim (h _ (buy q).1)
  unfold finished step;dsimp only;rw [e];exact h

theorem run_state (a : i.Input) (t : i.Accurate s) (n : Nat) :
    i.Accurate (repeatN i.step s n) := by
  induction n with
  | zero => exact t
  | succ n ih => rw [repeatN];exact round a ih

theorem terminates (a : i.Input) (t : i.Accurate s) {n : Nat} (cap : i.potential s < n) :
    finished (repeatN i.step s n) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases z : finished s
    · have u (k : Nat) : finished (repeatN i.step s k) := by
        induction k with
        | zero => exact z
        | succ k h => rw [repeatN];exact terminal h i
      exact u _
    · rw [Bit.repeat_succ]
      exact ih (round a t) (by have := progress a t z;omega)

variable [DecidableEq V]
def run (i : Instance V) := repeatN i.step (empty i.vs) (3*i.vs.length+1)

theorem done (a : i.Input) : i.Accurate i.run ∧ finished i.run := by
  have e := initial_accurate a
  refine ⟨run_state a e _,terminates a e ?_⟩
  unfold potential active
  have u := List.length_filter_le (i.burning (empty i.vs)) (empty i.vs).groups
  have k : (empty i.vs).groups.length = i.vs.length := by simp [empty,singles]
  omega

end Offline2087.Growth.Instance
