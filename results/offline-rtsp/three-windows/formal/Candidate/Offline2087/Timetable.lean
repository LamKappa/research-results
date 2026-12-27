import Candidate.Offline2087.BandBudget
namespace Offline2087.Color.System
open OnlineRTSP OnlineRTSP.Network Offer Pieces

variable {V C : Type} [DecidableEq C] (a : System C V)
def rank (c : C) := a.labels.idxOf c
def moment (c : C) := sumOn (a.labels.take (a.rank c)) a.budget
def owner (s : Slot) := (a.labels[s.number/4]?).getD a.seed
def subs (c : C) := pieces (a.rank c) (a.moment c) (a.budget c)
def plan := a.labels.flatMap a.subs

structure Schedule : Prop where
  data : a.Data
  funded : ∀ c, 0≤a.budget c
  full : sumOn a.labels a.budget=1

variable {a} {s : Slot} {c : C}

theorem Schedule.location (h : a.Schedule) {pre post : List C} (e : a.labels=pre++c::post) :
    a.rank c=pre.length ∧ a.moment c=sumOn pre a.budget := by
  have k := h.data.labels_clean
  rw [e,List.nodup_append] at k
  have t : c ∉ pre := fun m => k.2.2 _ m _ (.head _) rfl
  have tag : a.rank c=pre.length := by
    rw [rank,e,List.idxOf_append,ite_eq_right t,List.idxOf_cons_self,Nat.zero_add]
  rw [moment,tag,e,List.take_left]
  exact ⟨rfl,rfl⟩

theorem Schedule.time (h : a.Schedule) (c : C) : 0 ≤ a.moment c ∧ a.moment c+a.budget c≤1 := by
  obtain ⟨p,q,e⟩ := List.append_of_mem (h.data.labels_full c)
  have a₀ := h.full
  rw [e,sum_append] at a₀
  change sumOn p a.budget+(a.budget c+sumOn q a.budget)=1 at a₀
  rw [(h.location e).2]
  have b : 0≤sumOn q a.budget := nn_sum (fun _ _ => h.funded _)
  exact ⟨nn_sum (fun _ _ => h.funded _),by grind⟩

theorem Schedule.spec (h : a.Schedule) (m : s ∈ a.subs c) :
    Clean s ∧ a.moment c ≤ s.clock ∧ s.clock+s.amount ≤ a.moment c+a.budget c ∧
      4*a.rank c ≤ s.number ∧ s.number < 4*a.rank c+4 :=
  good _ (h.time c).1 (h.funded c) (h.time c).2 s m

theorem Schedule.decoded (h : a.Schedule) (m : s ∈ a.subs c) : a.owner s=c := by
  obtain ⟨_,_,_,i,j⟩ := h.spec m
  have pos : a.rank c < a.labels.length := List.idxOf_lt_length_of_mem (h.data.labels_full c)
  rw [owner,show s.number/4=a.rank c by omega,List.getElem?_eq_getElem pos]
  exact List.getElem_idxOf pos

theorem Schedule.certificate (h : a.Schedule) {pre l : List C} (e : a.labels=pre++l) :
    covers (sumOn pre a.budget) (l.flatMap a.subs) ∧
    (l.flatMap a.subs).Pairwise (fun s t => s.number<t.number) ∧
    ∀ s ∈ l.flatMap a.subs, 4*pre.length≤s.number := by
  induction l generalizing pre with
  | nil =>
    have m : a.labels=pre := by simpa using e
    rw [←m]
    exact ⟨h.full,List.Pairwise.nil,fun _ k => False.elim (by contradiction)⟩
  | cons c l ih =>
    have u := h.location e
    obtain ⟨x,y,z⟩ := ih (pre:=pre++[c]) (by rw [e,List.append_assoc,List.singleton_append])
    rw [sum_append,show sumOn [c] a.budget=a.budget c by exact Rat.add_zero _] at x
    rw [List.length_append,List.length_singleton] at z
    rw [List.flatMap_cons]
    refine ⟨?_,List.pairwise_append.mpr ⟨Pieces.sorted ..,y,?_⟩,?_⟩
    · rw [subs,u.2]
      exact advance _ (h.funded _) x
    · intro v m w k
      have p := (h.spec m).2.2.2.2
      have b := z w k
      rw [u.1] at p;omega
    · intro v m
      rcases List.mem_append.mp m with m|m
      · have l := (h.spec m).2.2.2.1
        rw [u.1] at l;exact l
      · have := z _ m;omega

theorem Schedule.plan (h : a.Schedule) :
    covers 0 a.plan ∧ a.plan.Pairwise (fun s t => s.number<t.number) ∧ ∀ s ∈ a.plan, Clean s := by
  obtain ⟨x,y,_⟩ := h.certificate (pre:=[]) (l:=a.labels) rfl
  refine ⟨x,y,?_⟩
  intro s m
  obtain ⟨c,_,u⟩ := List.mem_flatMap.mp m
  exact (h.spec u).1

theorem Schedule.clock (h : a.Schedule) (m : s ∈ a.plan) :
    a.moment (a.owner s) ≤ s.clock ∧ s.clock+s.amount ≤ a.moment (a.owner s)+a.budget (a.owner s)
      ∧ a.rank (a.owner s)=s.number/4 := by
  obtain ⟨c,_,u⟩ := List.mem_flatMap.mp m
  rw [h.decoded u]
  obtain ⟨_,p,q,x,y⟩ := h.spec u
  exact ⟨p,q,by omega⟩

theorem Schedule.mono (h : a.Schedule) {c b : C} (p : a.rank c≤a.rank b) :
    a.moment c ≤ a.moment b := by
  have e := List.take_append_drop (a.rank c) (a.labels.take (a.rank b))
  rw [List.take_take,Nat.min_eq_left p] at e
  unfold moment
  rw [←e,sum_append]
  have k : 0≤sumOn ((a.labels.take (a.rank b)).drop (a.rank c)) a.budget :=
    nn_sum (fun _ _ => h.funded _)
  grind

end Offline2087.Color.System
