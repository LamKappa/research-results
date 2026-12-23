import Candidate.StopAssignments
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

variable {act : Action}

theorem permits_zero (m : Dock V) (r : V→Rat) (a : Action) (zero : 0∈(m.firstCheck r a).heads)
    (l : List V) : FirstBill (m.amounts r a) m.X l (m.trimmedTest r a) :=
  .inl (List.mem_append_left _ zero)

theorem Licensed.kickoff (h : Licensed m r C) (q : Lawful m.requests m.order act) :
    FirstBill (m.amounts r act) m.X (m.hand act).2.2.1 (m.trimmedTest r act) := by
  cases act with
  | direct | child | bulk | measured => exact permits_zero _ _ _ (.head _) _
  | keep w sel q0 => exact h.prior q (h.kept_primary q.2 w) _
  | mix w f n i q0 tree =>
    exact h.prior q (h.mix_primary q0 w f tree i q.2.2.1 q.2.1) _
  | front t k j q0 tree =>
    have hit := h.front_primary (l:=t) q0 k j tree q.1 (valid_head q.1 q.2.1)
    exact .inr (.inl ⟨m.chair j,_,rfl,List.mem_append_left _ hit⟩)

theorem Licensed.work (h : Licensed m r C) (q : Lawful m.requests m.order act) :
    let z := m.decisionAt r act
    Apportion m.d m.X z.cleared z.line m.parts m.rings z.lots z.trial := by
  let v := h.opened q
  have fit (x : V) (i : x∈(m.decisionAt r act).line) : x∈m.X :=
    v.order.subset (List.mem_append_right _ i)
  exact ⟨v.order,(h.metric.todos m.done).1,fun _ a => (h.pays_local a q).1,
    fun _ a => (tariff_length m r a).1,
    fun _ a => (h.pays_local (fit _ a) q).2.1.partition,
    fun _ a => (h.pays_local (fit _ a) q).2.2⟩

end OnlineRTSP.Advance.Dock

