import Candidate.OnTheRoad
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

open Batch

structure Licensed (m : Dock V) (r : V→Rat) (C : Rat) : Prop extends Certified m r C where
  small : m.launch.x≤45/100
  legal : AllowedTarget (activeCount m.groups).val m.launch.x m.launch.cell.target
  picked : ∃ u, pickCell m.launch.x m.launch.masses=some (m.launch.cell,u)

variable {q : Index}

theorem Licensed.singleton (h : Licensed m r C) (visible : q.val<m.requests.menu.ask) :
    m.idsOf q=[m.chair q] := by
  have known : Deterministic.singleton (bag m.groups q)=true :=
    (allowed_watch h.book.mu_nonneg h.book.normalized (c:=m.launch.cell)
      (Deterministic.spare m.launch m.offer) m.launch.excess h.legal).2 q visible
  unfold chair idsOf
  cases e : bag m.groups q with
  | single x => rfl
  | blank | join => rw [e] at known;contradiction

theorem Licensed.identify (h : Licensed m r C) (visible : q.val<m.requests.menu.ask) :
    m.launch.remain q = m.groups.residual (m.chair q) ∧
    m.offer.old q = m.tariff.old (m.chair q) ∧
    m.offer.reserve q = m.tariff.reserve (m.chair q) ∧
    m.launch.masses q = m.groups.mu (m.chair q) := by
  have unit (f : V→Rat) : vectorize m.groups f q=f (m.chair q) := by
    change sumOn (m.idsOf q) f=_
    rw [h.singleton visible]
    exact Rat.add_zero _
  rw [h.balance,h.mass]
  exact ⟨unit _,unit _,unit _,unit _⟩

theorem Licensed.absent (h : Licensed m r C) (visible : q.val<m.requests.menu.ask)
    (absent : q.val∉m.order) : m.offer.old q=2*m.launch.remain q/3 := by
  obtain ⟨a,b,_,_⟩ := h.identify visible
  rw [a,b]
  by_cases x : m.chair q ∈ m.P
  · have n : ¬0<m.launch.remain q := fun v => absent ((m.is_heard q).mpr ⟨visible,v,x⟩)
    have c : m.tariff.old (m.chair q)≤2*m.groups.residual (m.chair q)/3 :=
      h.early.pick.caps.cap _
    have z : 0≤m.tariff.old (m.chair q) := h.early.pick.caps.old_nonneg _
    rw [a] at n;grind
  · exact (h.old_off x).1

theorem Licensed.authorized (h : Licensed m r C) :
    m.requests.menu.ask≤3 := (allowed_watch h.book.mu_nonneg h.book.normalized
      (c:=m.launch.cell) (Deterministic.spare m.launch m.offer) m.launch.excess h.legal).1

end OnlineRTSP.Advance.Dock

