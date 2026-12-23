import Candidate.UniformAward
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Licensed.shown (h : Licensed m r C) (b : k.val<m.requests.heads) :
    m.idsOf k=[m.chair k] := by
  let g := (modeAt (Deterministic.spare m.launch m.offer) m.launch.excess m.launch.cell.target.mode).2
  have lim : k.val<countLimit (activeCount m.groups).val g (canPromote m.groups) := b
  have solo : Deterministic.singleton (bag m.groups k)=true := by
    by_cases z : k<activeCount m.groups
    · exact active_group h.book.mu_nonneg h.book.normalized k z
    have alt : countLimit (activeCount m.groups).val g (canPromote m.groups)=(activeCount m.groups).val ∨
        (countLimit (activeCount m.groups).val g (canPromote m.groups)=(activeCount m.groups).val+1 ∧
        canPromote m.groups=true) := by
      cases g <;> cases canPromote m.groups <;> simp [countLimit]
    have e : k=activeCount m.groups ∧ canPromote m.groups=true := by
      rcases alt with z0|⟨w,u⟩
      · rw [z0] at lim;exact False.elim (z lim)
      · rw [w] at lim;exact ⟨Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ lim) (Nat.le_of_not_lt z)),u⟩
    rw [e.1];exact e.2
  unfold chair idsOf
  cases e : bag m.groups k with
  | single x => rfl
  | blank | join => rw [e] at solo;contradiction

theorem Licensed.primary_mem (h : Licensed m r C) (b : k.val<m.requests.heads) :
    m.chair k∈m.groups.clients :=
  (stable_groups h.toCertified).subset
    (List.mem_flatMap.mpr ⟨k,all4 k,by rw [h.shown b];exact .head _⟩)

theorem Licensed.primary_price (h : Licensed m r C) (b : k.val<m.requests.heads)
    (hit : x∈m.idsOf k) (act : Action) (live : (m.trialRule x k act).2.2.1=true → k.val∈m.order) :
    (m.amounts r act x).initial=(billAt m.status (m.cashAt r) k (m.trialRule x k act)).initial := by
  have e := (h.totals_at live).2.2
  have u := h.shown b
  rw [u] at hit e
  obtain rfl := List.mem_singleton.mp hit
  rw [amounts,h.inscribed (show m.chair k∈m.idsOf k by rw [u];exact .head _) act]
  exact (Rat.add_zero _).symm.trans e

theorem Licensed.at_observer (h : Licensed m r C) (p : k.val∈m.order) :
    k.val<m.requests.heads ∧ m.chair k∈m.P ∧ m.chair k∈m.idsOf k := by
  obtain ⟨e,_,m0⟩ := (m.is_heard k).mp p
  exact ⟨Nat.lt_of_lt_of_le e h.limits.1,m0,by rw [h.singleton e];exact .head _⟩

end OnlineRTSP.Advance.Dock

