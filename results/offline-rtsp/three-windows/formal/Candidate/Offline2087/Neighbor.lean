import Candidate.Offline2087.LayerTrace

namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment
variable {V : Type} [DecidableEq V]

structure Neighbor (vs : List V) (o : V) (p : V → Rat)
    (t u : Trial V) (l : List (Segment V)) (cost : Edge V → Rat) (lam : Rat) : Prop where
  budget : Budget vs o (history l) p lam
  first : Limit vs o p (history l) cost lam t
  second : Limit vs o p (history l) cost lam u
  nn : ∀ s ∈ l, 0 ≤ s.dt
  paired : ∀ s ∈ l, 0<s.dt → SplitLayer (o:=o) vs t u s

variable {vs : List V} {o : V} {p y : V → Rat} {t u : Trial V}
    {l : List (Segment V)} {cost : Edge V → Rat} {lam : Rat}
    {d : Space V} {D : Rat} {F : Fund V}

def takePositive (l : List (Segment V)) := l.filter (fun s => decide (0<s.dt))

omit [DecidableEq V] in
theorem skip_zero (l : List (Segment V)) (h : ∀ s ∈ l, 0 ≤ s.dt) (f : Lot V → Rat)
    (zero : ∀ C, f ⟨C,0⟩=0) :
    sumOn (history (takePositive l)) f = sumOn (history l) f := by
  rw [sum_history,sum_history,takePositive,Join.sum_mask]
  apply sumOn_congr
  intro s m
  unfold Join.chooseOn
  split
  · rfl
  · next a =>
    have t := h s m
    have e : s.dt=0 := by grind
    simp only [e,zero,all_zero]

theorem Neighbor.positive (h : Neighbor vs o p t u l cost lam) :
    Neighbor vs o p t u (takePositive l) cost lam := by
  have z (S) : debt vs (history (takePositive l)) S=debt vs (history l) S :=
    skip_zero l h.nn _ (fun _ => by dsimp only;split <;> rfl)
  have eq (e) : load (history (takePositive l)) e=load (history l) e :=
    skip_zero l h.nn (useOn e) (fun _ => by unfold useOn;split <;> rfl)
  have transport (a : Trial V) (t : Limit vs o p (history l) cost lam a) :
      Limit vs o p (history (takePositive l)) cost lam a := by
    refine ⟨t.toSpanning,fun e m => (eq e).trans (t.tight _ m),?_⟩
    intro C m
    exact ⟨(t.closed C m).1,(z _).trans (t.closed C m).2⟩
  refine ⟨⟨?_,fun C m => by rw [z];exact h.budget.localBound C m⟩,
    transport _ h.first,transport _ h.second,
    fun s m => h.nn s (List.mem_filter.mp m).1,fun s m => h.paired s (List.mem_filter.mp m).1⟩
  intro t m
  obtain ⟨s,k,d⟩ := List.mem_flatMap.mp m
  exact h.budget.nn t (List.mem_flatMap.mpr ⟨s,(List.mem_filter.mp k).1,d⟩)

theorem Neighbor.critical (all : ∀ v, v ∈ vs) (h : Neighbor vs o p t u l cost lam)
    (positive : ∀ s ∈ l, 0<s.dt)
    (safe : ∀ a ∈ F, load (history l) a.1 ≤ cost a.1)
    (home : homeAmount o (history l) ≤ 2*D) (dom : ∀ e, fare d e ≤ cost e)
    (pert : fundCost F cost ≤ price d F+D)
    (low : prize vs p o t.out < quota vs p y)
    (high : quota vs p y ≤ prize vs p o u.out) :
    Critical vs o p y F d D t.out u.out l cost lam := by
  have a := h.first.pruned h.budget
  have b := h.second.pruned h.budget
  have k (s) (m : s ∈ l) := h.paired s m (positive _ m)
  have tight (e) (m : e ∈ extend t.out u.out) : load (history l) e=cost e := by
    rcases (in_extend ..).mp m with j|j
    · exact h.first.tight _ (t.sub.subset j)
    · exact h.second.tight _ (u.sub.subset j)
  exact ⟨h.budget,safe,home,dom,pert,
    ⟨fun e m => h.first.tight e (t.sub.subset m),h.nn,
      fun s m => left_layer all (k s m) h.first h.budget⟩,
    ⟨tight,h.nn,fun s m => both_layer all (k s m) h.first h.second h.budget⟩,
    a.unused,b.unused,a.rooted,b.rooted,low,high⟩

theorem neighbors_suffice (all : ∀ v, v ∈ vs) (h : Neighbor vs o p t u l cost lam)
    (n : ∀ v ∈ vs, 0 ≤ p v) (input : RootCuts vs o F y) (zero : p o=0)
    (dia : Diameter d D)
    (safe : ∀ a ∈ F, load (history l) a.1 ≤ cost a.1)
    (home : homeAmount o (history l) ≤ 2*D) (dom : ∀ e, fare d e ≤ cost e)
    (pert : fundCost F cost ≤ price d F+D)
    (low : prize vs p o t.out < quota vs p y)
    (high : quota vs p y ≤ prize vs p o u.out) :
    Succeeds vs d p o (quota vs p y) (2*price d F+14*D)
      (useTwo vs d p o (quota vs p y) t.out u.out) := by
  have e : homeAmount o (history (takePositive l))=homeAmount o (history l) :=
    skip_zero l h.nn _ (fun _ => by dsimp only;split <;> rfl)
  refine physical all n input zero dia (h.positive.critical all ?_ ?_ ?_ dom pert low high)
  · intro s m;exact of_decide_eq_true (List.mem_filter.mp m).2
  · intro a m
    rw [load,skip_zero l h.nn _ (fun _ => by unfold useOn;split <;> rfl)]
    exact safe _ m
  · rwa [e]

end Offline2087.Quota
