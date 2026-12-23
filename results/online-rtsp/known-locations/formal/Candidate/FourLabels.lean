import Candidate.ReadyChoice
import Candidate.Style
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

open Batch

theorem stable_groups (h : Certified m r C) :
    (universe4.flatMap m.idsOf).Perm m.groups.clients := by
  have e : Packed m.groups.mu (bins m.groups) m.groups.clients :=
    pack_spec _ h.book.mu_nonneg
  have u := e.original
  obtain ⟨a,b,c,d,eq⟩ := list4 e.four
  unfold idsOf bag
  rw [eq]
  rw [eq] at u
  exact u

theorem Certified.distinct (q : Certified m r C) : m.groups.clients.Nodup :=
  (q.metric.nd.filter _).filter _

omit [DecidableEq V] in
theorem disjoint_entries {I : Type} {f : I→List V} {l : List I}
    (nd : (l.flatMap f).Nodup) {i j : I} (a : i∈l) (b : j∈l)
    (p : x∈f i) (q : x∈f j) : i=j := by
  induction l with
  | nil => contradiction
  | cons h l ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_,u,v⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp a with e|ha <;> rcases List.mem_cons.mp b with z|hb
    · exact e.trans z.symm
    · exact False.elim (v x (e ▸ p) x (List.mem_flatMap.mpr ⟨_,hb,q⟩) rfl)
    · exact False.elim (v x (z ▸ q) x (List.mem_flatMap.mpr ⟨_,ha,p⟩) rfl)
    · exact ih u ha hb

theorem Certified.at_bag (q : Certified m r C) {i : Index} (a : x∈m.idsOf i) :
    m.indexed x=some i := by
  have n := (stable_groups q).symm.nodup q.distinct
  cases eq : m.indexed x with
  | none =>
    have no := List.find?_eq_none.mp eq i (all4 i)
    simp [a] at no
  | some j =>
    unfold indexed at eq
    have b := List.find?_some eq
    have k : x∈m.idsOf j := of_decide_eq_true b
    exact congrArg some (disjoint_entries n (all4 j) (all4 i) k a)

theorem Certified.on_bag (h : Certified m r C) (v : x∈m.groups.clients) :
    ∃ i : Index,x∈m.idsOf i := by
  obtain ⟨i,_,g⟩ := List.mem_flatMap.mp ((stable_groups h).symm.subset v)
  exact ⟨i,g⟩

theorem Certified.inscribed (h : Certified m r C) {i : Index} (a : x∈m.idsOf i) (act : Action) :
    m.instruction act x=m.trialRule x i act := by
  rw [instruction,h.at_bag a];rfl

theorem Certified.no_ticket (h : Certified m r C) (off : x∉m.groups.clients) (act : Action) :
    m.instruction act x=(0,false,false,false) := by
  have e : m.indexed x=none := by
    apply List.find?_eq_none.mpr;intro i a
    have k : x∉m.idsOf i := fun g => off ((stable_groups h).subset
      (List.mem_flatMap.mpr ⟨i,a,g⟩))
    simp [k]
  rw [instruction,e];rfl

end OnlineRTSP.Advance.Dock

