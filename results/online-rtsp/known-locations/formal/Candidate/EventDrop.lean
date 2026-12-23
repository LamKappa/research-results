import Candidate.Events
namespace OnlineRTSP.Geo
open Network

variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}


omit [DecidableEq V] in
theorem filter_count {X : Type} (l : List X) {p q : X → Bool}
    (h : ∀ a ∈ l, q a=true → p a=true) :
    (l.filter q).length ≤ (l.filter p).length := by
  apply List.Sublist.length_le
  apply List.sublist_filter_iff.mpr
  exact ⟨_,List.filter_sublist,(List.filter_eq_self.mpr
    (fun _ m => h _ (List.mem_filter.mp m).1 (List.mem_filter.mp m).2)).symm⟩

def outside {V : Type} (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) :=
  (cart se pool).filter (hit d s)

def remaining (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) :=
  (labelList se s).length + (outside d pool se s).length

theorem Later.labels (h : Later se s t) :
    (labelList se t).length ≤ (labelList se s).length :=
  filter_count _ (fun i m q => decide_eq_true (h.roots i m (of_decide_eq_true q)))

theorem Later.hit (h : Later se s t) (e : Basis pool se) (p : Ball V × V)
    (m : p ∈ cart se pool) (v : Geo.hit d t p=true) : Geo.hit d s p=true := by
  have := h.rad e (cart_mem.mp m).1
  have k := of_decide_eq_true v
  exact decide_eq_true (by grind)

theorem Later.outside (h : Later se s t) (e : Basis pool se) (d : Space V) :
    (Geo.outside d pool se t).length ≤ (Geo.outside d pool se s).length :=
  filter_count _ (h.hit e)

theorem close_decreases (e : Basis pool se) (h : Valid d se s) {p : Ball V × Ball V}
    (c : collision d pool se s=some p) :
    (labelList se (resolve d pool se s)).length < (labelList se s).length := by
  have ⟨_,b,ne,_⟩ := collision_spec c
  have r := h.member _ b
  have z := h.fixed _ b
  refine Join.strict_progress _ _ (fun i m q =>
    decide_eq_true ((closedAt e h).2.1.roots i m (of_decide_eq_true q))) r (decide_eq_true z) ?_
  simp only [active,resolve,c,absorb,z,ite_true]
  exact decide_eq_false ne

def Separate (d : Space V) (se : List (Ball V)) (s : Stage V) :=
  ∀ i ∈ se, ∀ j ∈ se, s.rep i≠s.rep j → s.rad i+s.rad j < d.d i.1 j.1

theorem clear (c : closing d se s=none) : Separate d se s := by
  intro i m j n ne
  have h := List.find?_eq_none.mp c (i,j) (cart_mem.mpr ⟨m,n⟩)
  rw [touch_iff] at h
  dsimp only at h;grind

theorem delay_clear (e : Basis pool se) (z : 0<delay d pool se s endTime) : Separate d se s := by
  intro i m j n ne
  have q := delay_ltPair d pool se s endTime (p:=(i,j)) (cart_mem.mpr ⟨m,n⟩)
  rw [delayPair,ite_eq_right ne] at q;dsimp only at q
  have v : 0 < speed se s i+speed se s j := by
    have := e.speed_pos s m;have := e.speed_pos s n;grind
  have g : 0 < (d.d i.1 j.1-s.rad i-s.rad j)/(speed se s i+speed se s j) := by grind
  have k := Rat.mul_pos g v
  rw [Rat.div_mul_cancel (Rat.ne_of_gt v)] at k;grind

theorem ends_point (e : Basis pool se) (le : s.time ≤ endTime)
    (never : collision d pool se (inflate se s (delay d pool se s endTime))=none)
    (less : delay d pool se s endTime < endTime-s.time) :
    ∃ p ∈ cart se pool, hit d s p=true ∧ hit d (tick d pool se s endTime) p=false := by
  let z := delay d pool se s endTime
  have ok := delay_pos e d le
  rcases delay_cases d pool se s endTime with eq|⟨p,v,m⟩|⟨p,v,m⟩
  · grind
  · have ⟨a,b⟩ := cart_mem.mp v
    rw [delayPair] at m
    split at m
    · grind
    · rename_i diff
      have f := clear (Option.map_eq_none_iff.mp never) _ a _ b diff
      have key : (d.d p.1.1 p.2.1 - s.rad p.1 - s.rad p.2) /
          (speed se s p.1+speed se s p.2) ≤ z := by unfold z;grind
      have pos : 0 < speed se s p.1+speed se s p.2 := by
        have := e.speed_pos s a;have := e.speed_pos s b;grind
      have r := Rat.mul_le_mul_of_nonneg_right key (Rat.le_of_lt pos)
      rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at r
      unfold z at r;simp only [inflate] at f;grind
  · rw [delayPoint] at m
    split at m
    · rename_i first
      have v0 := e.speed_pos s (cart_mem.mp v).1
      have u := congrArg (fun t => t*speed se s p.1) m
      rw [Rat.div_mul_cancel (Rat.ne_of_gt v0)] at u
      refine ⟨p,v,first,?_⟩
      unfold tick resolve;rw [never]
      apply decide_eq_false;simp only [inflate];grind
    · grind

theorem step_decreases (e : Basis pool se) (h : Valid d se s) (le : s.time ≤ endTime) :
    let t := tick d pool se s endTime
    t.time=endTime ∨ remaining d pool se t < remaining d pool se s := by
  intro t
  obtain ⟨_,after,eq,bound,_⟩ := tick_facts e h le
  let v := inflate se s (delay d pool se s endTime)
  have valid := h.inflate e (delay_pos e d le)
  by_cases x : t.time=endTime
  · exact .inl x
  right
  have limit : delay d pool se s endTime < endTime-s.time := by unfold t at x;grind
  unfold remaining
  cases c : collision d pool se v with
  | some p =>
    have k := close_decreases e valid c
    exact Nat.add_lt_add_of_lt_of_le k (after.outside e d)
  | none =>
    obtain ⟨p,m,u,w⟩ := ends_point e le c limit
    have k := Join.strict_progress (hit d s) (hit d t) (after.hit e) m u w
    exact Nat.add_lt_add_of_le_of_lt after.labels k

end OnlineRTSP.Geo
