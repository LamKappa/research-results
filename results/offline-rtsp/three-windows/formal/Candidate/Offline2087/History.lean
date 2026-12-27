import Candidate.Offline2087.Clash
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Payment Quota

variable {V : Type} [DecidableEq V] {s t z : State V} {i : Instance V} {m : Move V}
    {b : Scene V} {β : Rat} {n : Nat}

omit [DecidableEq V] in
theorem quiet_home (h : i.Accurate s) (v : Instance.finished s) (q : m.Legal s i) :
    m.dt=0 := by
  have p : m.paid=none := by
    cases k : m.paid with
    | none => rfl
    | some e => exact False.elim (v _ (q.opened k))
  by_cases a : 0<m.dt
  · obtain ⟨C,l,r,_⟩ := q.full p a
    have u := (List.mem_filter.mp l).1
    obtain ⟨x,g⟩ := h.parts.parts.nonempty _ u
    exact False.elim (v (i.root,x) ⟨C,u,by simp [crosses,r,g]⟩)
  · have := q.duration;grind

omit [DecidableEq V] in
theorem no_later (h : Sync i.vs s t) (u : i.Accurate s) (v : i.Accurate t)
    (done : Instance.finished t) (q : m.Legal s i) : m.dt=0 := by
  by_cases a : 0 < m.dt
  · obtain ⟨C,x,y⟩ := u.parts.parts.find i.root
    have active : C ∈ m.active s :=
      List.mem_filter.mpr ⟨x,q.awake x (by simp [Instance.burning,y])⟩
    have same : ConstantOn C t.bought := fun e k =>
      no_cross q a active ((h.load e).trans (v.tight e k))
    have whole := closed_root v.parts done i.root C same y
    apply quiet_home u _ q
    intro e p;obtain ⟨D,r,k⟩ := p
    obtain ⟨i₀,b⟩ := u.parts.parts.nonempty D r
    have eq := u.parts.parts.eq r x b (whole i₀)
    rw [eq,crosses,whole,whole] at k;contradiction
  · have := q.duration;grind

omit [DecidableEq V] in
theorem still_bounded (a : i.Input) (t : i.Accurate s) (q : m.Legal s i) {D : Rat}
    (fees : ∀ e, i.c e ≤ D) (prior : homeAmount i.root s.dual ≤ D) :
    homeAmount i.root (m.apply s).dual ≤ D := by
  by_cases h : Instance.finished s
  · have z := quiet_home t h q
    change homeAmount _ ((m.piece s).lots++s.dual) ≤ D
    rw [homeAmount,sum_append,Move.piece,Segment.lots,sum_map]
    simp only [z,ite_self,all_zero,Rat.zero_add]
    exact prior
  · obtain ⟨v,k⟩ := Instance.rootCross t h
    obtain ⟨C,m',r⟩ := t.parts.parts.find i.root
    have f : C v=false := by
      obtain ⟨P,u,l⟩ := speed_open (a:=s.groups) (fun _ m => (List.mem_filter.mp m).1) k
      change (P i.root ^^ P v)=true at l
      by_cases b : C v=true
      · by_cases e : P i.root=true
        · have eq := t.parts.parts.eq u m' e r
          rw [eq,r,b] at l;contradiction
        · have pv : P v=true := by grind
          have eq := t.parts.parts.eq u m' pv b
          rw [eq,r,b] at l;contradiction
      · grind
    obtain ⟨p,c,_⟩ := q.stepBudget a t
    exact Rat.le_trans (Instance.carry p (c C m') r f)
      (Rat.le_trans ((q.preserve a t).budget _) (fees _))

namespace Chain

omit [DecidableEq V] in
theorem head (q : Chain b β z n s) : Node b β s := by
  cases q with
  | stop a _ => exact a
  | cons a _ _ => exact a

omit [DecidableEq V] in
theorem endNode (q : Chain b β z n s) : Node b β z ∧ Instance.finished z := by
  induction q with
  | stop a e => exact ⟨a,e⟩
  | cons _ _ _ ih => exact ih

omit [DecidableEq V] in
theorem subset (q : Chain b β z n s) : s.bought ⊆ z.bought ∧ s.asleep ⊆ z.asleep := by
  induction q with
  | stop => exact ⟨fun _ m => m,fun _ m => m⟩
  | @cons n s m _ _ _ ih =>
    exact ⟨fun _ h => ih.1 (bought_more m s h),fun _ h => ih.2 (List.mem_append_right _ h)⟩

omit [DecidableEq V] in
theorem transfer (q : Chain b β z n s) (a : b.Ready) (p : 0 ≤ β) {D : Rat}
    (fees : ∀ e, b.test.c e ≤ D) (prior : homeAmount b.root s.dual ≤ D)
    (pos : ∀ x ∈ s.log, 0≤x.dt) :
    homeAmount b.root z.dual ≤ D ∧ ∀ x ∈ z.log, 0≤x.dt := by
  induction q with
  | stop => exact ⟨prior,pos⟩
  | cons h w _ ih =>
    apply ih (still_bounded (a.data p) h.ok w.legal fees prior)
    intro x m
    rcases List.mem_cons.mp m with e|k
    · rw [e];exact w.legal.duration
    · exact pos x k

theorem limit (q : Chain b β z n s) :
    Limit b.vs b.root b.reward z.dual b.test.c β z.read := by
  obtain ⟨h,e⟩ := q.endNode
  exact ⟨completed h.ok.parts e _ _,h.ok.tight,h.ok.closed⟩

omit [DecidableEq V] in
theorem rank (q : Chain b β z n (m.apply s)) (u : Node b β s) :
    ∀ C ∈ s.groups, PackedRank b.vs z.bought C := by
  intro C h
  apply Rat.le_trans (u.ok.parts.dense C h)
  exact Rat.add_le_add_right.mpr (internal_le
    (fun _ t => q.subset.1 (bought_more m s t)) u.ok.parts.nodup C)

omit [DecidableEq V] in
theorem sleeping (q : Chain b β z n (m.apply s)) : m.off s ⊆ z.asleep :=
  fun _ t => q.subset.2 (List.mem_append_left _ t)

omit [DecidableEq V] in
theorem snap (q : Chain b β z n (m.apply s)) (u : Node b β s) :
    Snapshot b.vs z.bought (m.active s) (m.off s) := by
  have f : (m.active s++m.off s).Perm s.groups := List.filter_append_perm ..
  exact ⟨(u.ok.parts.parts.perm f.symm).count b.vs,fun C k => q.rank u C (f.mem_iff.mp k)⟩
end Chain
end Offline2087.Growth
