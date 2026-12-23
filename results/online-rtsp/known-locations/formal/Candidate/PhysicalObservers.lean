import Candidate.PrimaryGroups
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

def eligible (w : List Nat) := universe4.filter (fun i => decide (i.val∈w))
def places (m : Dock V) (w : List Nat) := (eligible w).map m.chair

theorem Licensed.unique_chair (h : Licensed m r C) {j : Index}
    (a : k.val∈m.order) (b : j.val∈m.order) (e : m.chair k=m.chair j) : k=j := by
  have x := h.at_bag (h.at_observer a).2.2
  have y := h.at_bag (h.at_observer b).2.2
  rw [e,y] at x
  exact (Option.some.inj x).symm

theorem Licensed.record (h : Licensed m r C) {ks : List Index} (nd : ks.Nodup)
    (a : ∀ k∈ks,k.val∈m.order) : (ks.map m.chair).Nodup := by
  induction ks with
  | nil => exact .nil
  | cons i ks ih =>
    obtain ⟨off,clean⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih clean (fun _ v => a _ (.tail _ v))⟩
    intro eq
    obtain ⟨j,v,k⟩ := List.mem_map.mp eq
    have t := h.unique_chair (a j (.tail _ v)) (a i (.head _)) k
    exact off (t ▸ v)

theorem cost_four (f : Index→Rat) : sumOn universe4 f=total f := by
  simp only [universe4,sumOn,List.foldr_cons,List.foldr_nil,total];grind

theorem Licensed.measured_sum (_h : Licensed m r C) {w : List Nat} (a : w⊆m.order) :
    sumOn (m.places w) (m.realized r)=subtotal w (m.cashAt r) := by
  rw [places,sum_map,eligible,Join.sum_mask,Join.bill,cost_four,subtotal]
  apply congrArg total
  funext i
  unfold Join.chooseOn
  simp only [decide_eq_true_eq,List.contains_iff_mem]
  split
  · rename_i positive
    change _=m.live r i
    rw [live,ite_eq_left (a positive)]
  · rfl

theorem Licensed.visited (h : Licensed m r C) {w : List Nat} (p : w⊆m.order) :
    Geo.Samples m.d m.pool m.seeds m.late m.o r m.time m.done m.left (m.places w)
      m.reading (m.realized r) := by
  have inc (i : Index) (v : i∈eligible w) : i.val∈m.order :=
    p (of_decide_eq_true (List.mem_filter.mp v).2)
  refine ⟨h.record ((show universe4.Nodup by decide +kernel).filter _) inc,
    ?_,fun x _ => h.clocking x,?_⟩
  · intro x v
    obtain ⟨j,u,rfl⟩ := List.mem_map.mp v
    have k := (h.at_observer (inc _ u)).2.1
    exact Geo.active_subset m.d m.pool m.seeds m.late m.o m.done (h.toStarts.appointments.fit1 k)
  · intro x _
    change m.realized r x≤Refill.quote m.d m.pool x (m.rings x) r (m.reading x)
    unfold realized;grind

end OnlineRTSP.Advance.Dock

