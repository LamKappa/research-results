import Candidate.Inactive
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

def excluded (m : Dock V) := m.groups.clients.filter (fun x => decide (x∉m.X))
def retired (m : Dock V) (r : V→Rat) (act : Action) :=
  sumOn m.excluded (fun x => (m.amounts r act x).loss)

theorem Certified.split_sum (h : Certified m r C) {f : V→Rat}
    (zero : ∀ x,x∉m.groups.clients → f x=0) :
    sumOn m.groups.clients f=sumOn m.X f+sumOn m.excluded f := by
  let l := m.groups.clients.filter (fun x => decide (x∈m.X))
  have q : sumOn m.X f=sumOn l f := by
    have a := sum_perm (Join.use_bits (h.metric.todos m.done).1
      (show l.Nodup from h.distinct.filter _) (show l⊆m.X from
        fun _ i => of_decide_eq_true (List.mem_filter.mp i).2)) f
    rw [←a,Join.sum_mask,Join.bill]
    apply sumOn_congr
    intro x m0
    rw [Join.chooseOn];split
    · rfl
    · rename_i no
      exact zero _ (fun y => no (decide_eq_true (List.mem_filter.mpr ⟨y,decide_eq_true m0⟩)))
  rw [q]
  unfold l excluded
  rw [Join.sum_mask,Join.sum_mask,Join.bill,Join.bill,←sumOn_add]
  apply sumOn_congr
  intro x _
  by_cases u : x∈m.X <;> simp [Join.chooseOn,u,Rat.add_zero,Rat.zero_add]

def Totalled (m : Dock V) (r : V→Rat) (a : Action) (test : Test) :=
  let l := m.amounts r a
  let I := m.groups.clients
  sumOn I (fun x => (l x).bid)=test.useTime ∧
    sumOn I (fun x => (l x).loss)=test.loss ∧
    sumOn I (fun x => (l x).initial)=test.N

theorem Certified.total_charge (h : Certified m r C)
    (law : Lawful m.requests m.order act)
    (passed : passes m.status (m.firstCheck r act)=true)
    (totals : Totalled m r act (m.firstCheck r act)) :
    GrossIssue (m.amounts r act) m.X m.status (m.firstCheck r act)
      (actionHead act) (m.retired r act) := by
  let f := m.amounts r act
  have v := h.cash
  have work : sumOn m.groups.clients (fun x => (f x).before)=m.launch.work := by
    rw [←v.2.2.2.2.2.2.2.1,h.balance,group_total m.groups h.book];rfl
  have one : sumOn m.X (fun x => (f x).before)=m.status.R := by
    rw [status,HeadRule.status,record_exact]
    rw [h.split_sum (f:=fun x => (f x).before) (fun x off => by
      unfold f;rw [h.off_grid off act];rfl)] at work
    have off : sumOn m.excluded (fun x => (f x).before)=0 := by
      rw [←sum_empty m.excluded]
      apply sumOn_congr
      intro x mem;exact (h.omitted (of_decide_eq_true (List.mem_filter.mp mem).2)).1
    rw [off,Rat.add_zero] at work;exact work
  obtain ⟨b,l,n⟩ := totals
  change sumOn m.groups.clients (fun x => (f x).bid)=_ at b
  change sumOn m.groups.clients (fun x => (f x).loss)=_ at l
  change sumOn m.groups.clients (fun x => (f x).initial)=_ at n
  have e (x) (mem : x∈m.excluded) := h.dead_charge (of_decide_eq_true (List.mem_filter.mp mem).2) law
  obtain ⟨p,k⟩ := law.rates m.status (m.cashAt r) m.halvesAt
    (readStop m.order (m.cashAt r) act.stop)
  refine ⟨p,k,passed,one,?_,?_,?_,?_,nn_sum (fun x h => (e x h).1)⟩
  · rw [status,HeadRule.status,record_exact]
    change m.launch.work≤_
    have a := h.cash.2.2.2.2.1
    have t := h.cash.2.2.2.2.2.1
    unfold Launch.L at t;grind
  · rw [h.split_sum (f:=fun x => (f x).bid) (fun x off => by
      unfold f;rw [h.off_grid off act];exact Rat.mul_zero _)] at b
    have z := sumOn_congr m.excluded (f:=fun x => (f x).bid)
      (g:=fun _ => 0) (fun x m => (e x m).2.1)
    rw [z,sum_empty,Rat.add_zero] at b;exact b
  · rw [h.split_sum (f:=fun x => (f x).loss) (fun x off => by
      unfold f;rw [h.off_grid off act];rfl)] at l
    exact l
  · rw [h.split_sum (f:=fun x => (f x).initial) (fun x off => by
      unfold f;rw [h.off_grid off act];rfl)] at n
    have z := sumOn_congr m.excluded (f:=fun x => (f x).initial)
      (g:=fun x => (f x).loss) (fun x m => (e x m).2.2)
    rw [z] at n;exact n

end OnlineRTSP.Advance.Dock

