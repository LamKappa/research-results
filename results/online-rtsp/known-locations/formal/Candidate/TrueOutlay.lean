import Candidate.StageJobs
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}
variable {served selected pre own P Q post pure delayed : List V} {tag : V→Bool}
    {trial : V→List V × List V} {mark : V→Rat} {stamp : V→Rat} {i j : V} {J : Nat}
variable {need : V→List V}

theorem Apportion.settle (h : Apportion d X taken line parts need lots trial) :
    Settlement d parts lots (extraPaid d taken lots trial) (nextRing taken trial) X taken line := by
  refine ⟨h.order,h.valid,?_,?_,?_⟩
  · intro x m
    rw [extraPaid];split
    · exact (Terms.limits (h.valid x m)).2.2.1
    · unfold Refill.gap;grind
  · intro x m
    rw [extraPaid,nextRing];split
    · rw [via_nil,d.diag];have p : 0≤ringGap d parts x := Geo.diameter_nonneg ..
      grind
    · rename_i k
      have w := (List.mem_append.mp (h.order.symm.subset m)).resolve_left k
      exact h.limit x w
  · intro x m
    rw [charge,extraPaid,ite_eq_left m,Lot.cleared]

theorem Apportion.task_cost (h : Apportion d X taken line parts need lots trial)
    (m : x∈X) (tag : V→Bool) (done : List V) :
    let b := beforeWork d done taken need tag lots trial x
    via d x x b.1≤b.2 := by
  have k : via d x x (need x)≤(lots x).bid+(lots x).capped := by
    rw [←h.matchL x m];exact (Terms.limits (h.valid x m)).2.2.2.2.1
  dsimp only [beforeWork,finishable,elapsed,extraPaid]
  by_cases p : x∈taken
  · rw [ite_eq_left p,ite_eq_left p]
    split
    · exact k
    · rw [List.cons_append,List.nil_append,via_step,d.diag,Rat.zero_add];exact k
  · rw [ite_eq_right p,ite_eq_right p,transfer_dist]
    unfold Refill.gap;grind

theorem Apportion.nonnegative (h : Apportion d X taken line parts need lots trial) (m : x∈X) :
    0≤elapsed lots (extraPaid d taken lots trial) x :=
  Rat.le_trans (Route.via_pos ..) (h.task_cost m (fun _ => false) [])

theorem holds (t : x∉pre → (trial x).1=[])
    (r : x∉pre → tag x=false) (inc : taken⊆pre) (no : x∉pre) (done : List V) (need : V→List V) :
    finishable done taken need tag trial x=[] := by
  have k : x∉taken := fun m => no (inc m)
  simp [finishable,k,transfer,t no,r no]

theorem ready_center {at0 : Rat} {l0 : List V}
    (pending : Excursion.Duties l0 (Geo.laterThan r time) u)
    (k : time≤at0) (front : tag x=true → x∉done → r x≤at0) :
    ∀ v∈transfer x done (tag x) u, r v≤at0 := by
  intro v m
  rcases List.mem_append.mp m with a|b
  · split at a
    · rename_i p
      obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp p
      obtain rfl := List.mem_singleton.mp a
      exact front f (of_decide_eq_true g)
    · contradiction
  · have w := pending.early v b
    unfold Geo.laterThan at w;grind

theorem Apportion.paid_at (a : Apportion d X taken line parts need lots trial)
    (m : x∈X) (only : x∈taken → ∀ v∈(if x∈done then [] else [x])++need x,r v≤time)
    (inc : x∈line → ∃ t≤time, Excursion.Duties (need x) (Geo.laterThan r t) (trial x))
    (front : tag x=true → x∉done → r x≤time) :
    Fits d r x time (beforeWork d done taken need tag lots trial x) := by
  refine ⟨a.task_cost m tag done,?_⟩
  change ∀ v∈finishable done taken need tag trial x,_
  unfold finishable
  split
  · rename_i k;exact only k
  · rename_i k
    obtain ⟨t,w,u⟩ := inc ((List.mem_append.mp (a.order.symm.subset m)).resolve_left k)
    exact ready_center u w front

end OnlineRTSP.Advance

