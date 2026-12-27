import Candidate.Offline2087.ReturnCode
import Candidate.Offline2087.RegionMarks
/-! Appendix A as a stand-alone problem, with arbitrary nonnegative
ordered-pair costs. A level may occur at any number of vertices. The
number of integers between two levels does not determine the running time. -/
namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network Color Channel Offer Quota Island


structure Request (V : Type) where
  vs : List V
  seed : V
  level : V → Nat
  need : V → Nat
  c : Edge V → Rat

namespace Request
variable {V : Type}
def zeroSpace (V : Type) : Space V :=
  ⟨fun _ _ => 0,fun _ => rfl,fun _ _ => rfl,fun _ _ => Rat.le_refl,fun _ _ _ => by grind⟩

variable [DecidableEq V] (q : Request V)
def axis : Axis V :=
  ⟨Offline2087.sorted (fun x => (q.level x:Rat)) q.vs,q.seed,fun _ => true,fun _ => 0⟩
def start (x : V) :=
  (q.axis.labels.find? (fun y => decide (q.need x≤q.level y))).getD q.seed
def data : Recovery V V :=
  ⟨q.vs,q.axis,q.axis.late,q.start,(fun i => [i]),Paint.blank,(fun _ => true),zeroSpace V⟩
def fee (i : V) (e : Edge V) := if q.data.usable i e.2 then 0 else q.c e
def charged (w : Edge V → Rat) (i : V) (e : Edge V) :=
  if q.data.usable i e.2 then 0 else w e
structure Valid : Prop where
  full : ∀ x, x ∈ q.vs
  clean : q.vs.Nodup
  possible : ∀ x, ∃ y, q.need x≤q.level y
  nonneg : ∀ e, 0≤q.c e

variable {q}
theorem Valid.clock (a : q.Valid) : q.axis.Good := by
  obtain ⟨_,t⟩ := sorted_all (fun x => (q.level x:Rat)) q.vs
  exact ⟨fun x => t.mem_iff.mpr (a.full x),t.nodup_iff.mpr a.clean,rfl,rfl,
    fun _ => ⟨Rat.le_refl,show (0:Rat)≤1 by decide⟩,fun _ => Rat.le_refl⟩

theorem Valid.sorted (a : q.Valid) {x y : V} (h : q.axis.rank x≤q.axis.rank y) :
    q.level x≤q.level y := by
  by_cases e : q.axis.rank x=q.axis.rank y
  · rw [a.clock.distinct e];omega
  have p := List.idxOf_lt_length_of_mem (a.clock.full x)
  have t := List.idxOf_lt_length_of_mem (a.clock.full y)
  have k : q.axis.labels.Pairwise (fun x y => (q.level x:Rat)≤(q.level y:Rat)) :=
    (sorted_all _ _).1
  have c := List.pairwise_iff_getElem.mp k _ _ p t (Nat.lt_of_le_of_ne h e)
  rw [List.getElem_idxOf p,List.getElem_idxOf t] at c
  exact Rat.natCast_le_natCast.mp c

theorem first_in (l : List V) (p : V → Bool) (x : V) (m : x∈l) (ok : p x=true) :
    ∃ y, l.find? p=some y ∧ p y=true ∧ l.idxOf y≤l.idxOf x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases k : p a=true
    · exact ⟨a,by simp [k],k,by rw [List.idxOf_cons_self];exact Nat.zero_le _⟩
    have n : a≠x := by intro q;rw [q] at k;contradiction
    obtain ⟨y,t,u,w⟩ := ih ((List.mem_cons.mp m).resolve_left (Ne.symm n))
    have z : a≠y := by intro q;rw [q] at k;contradiction
    exact ⟨y,by simp [k,t],u,by simp [List.idxOf_cons,n,z,w]⟩

theorem Valid.compat (a : q.Valid) {x y : V} (k : q.need x≤q.level y) :
    q.need x≤q.level (q.start x) ∧ q.axis.rank (q.start x)≤q.axis.rank y := by
  obtain ⟨v,e,p,u⟩ := first_in q.axis.labels (fun z => decide (q.need x≤q.level z))
    y (a.clock.full _) (decide_eq_true k)
  unfold start;rw [e]
  exact ⟨of_decide_eq_true p,u⟩

theorem Valid.start (a : q.Valid) (x : V) : q.need x≤q.level (q.start x) := by
  obtain ⟨_,k⟩ := a.possible x
  exact (a.compat k).1

theorem Valid.data (a : q.Valid) : q.data.Valid :=
  ⟨a.full,a.clean,a.clock,fun _ => rfl,rfl,.head _⟩

theorem Valid.usable (a : q.Valid) (i x : V) :
    q.data.usable i x=true ↔ q.axis.rank i≤q.axis.rank x := by
  rw [Recovery.usable_iff]
  constructor
  · rintro ⟨j,_,_,t,m⟩
    have e : x=j := List.mem_singleton.mp (show x ∈ [j] from m)
    rw [e];exact t
  · intro k
    exact ⟨_,a.clock.full x,rfl,k,.head _⟩
end Request
end Offline2087.Priority
