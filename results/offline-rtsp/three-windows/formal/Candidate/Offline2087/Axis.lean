import Candidate.Offline2087.Timetable
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network

/-- Colors, including inactive positions, in their original order.
At an equal timestamp the last active color is used. -/
structure Axis (C : Type) where
  labels : List C
  seed : C
  live : C → Bool
  left : C → Rat

namespace Axis
variable {C : Type} [DecidableEq C] (c : Axis C)
def rank (i : C) := c.labels.idxOf i
def before (i j : C) := decide (c.rank i≤c.rank j)
def available (t : Rat) (i : C) := c.live i && decide (c.left i ≤ t)
def prize (i : C) := -(c.rank i:Rat)
def place (t : Rat) := cheapest c.prize c.seed (c.labels.filter (c.available t))
def late := c.place 1

structure Good : Prop where
  full : ∀ i, i ∈ c.labels
  clean : c.labels.Nodup
  initial : c.live c.seed=true
  zero : c.left c.seed=0
  unit : ∀ i, 0≤c.left i ∧ c.left i≤1
  mono : ∀ {i j}, c.rank i≤c.rank j → c.left i≤c.left j

variable {c}
theorem Good.clock (h : c.Good) {x : Rat} (p : 0≤x) :
    c.live (c.place x)=true ∧ c.left (c.place x)≤x := by
  have m : c.place x ∈ c.seed::c.labels.filter (c.available x) := cheapest_mem ..
  rcases List.mem_cons.mp m with e|t
  · rw [e,h.zero];exact ⟨h.initial,p⟩
  · simpa only [available,Bool.and_eq_true,decide_eq_true_eq] using (List.mem_filter.mp t).2

theorem Good.last (h : c.Good) {x : Rat} {i : C} (u : c.live i=true) (p : c.left i≤x) :
    c.rank i ≤ c.rank (c.place x) := by
  have m : i ∈ c.labels.filter (c.available x) :=
    List.mem_filter.mpr ⟨h.full i,by simp [available,p,u]⟩
  have k : c.prize (c.place x) ≤ c.prize i := cheapest_le _ _ _ (.tail _ m)
  apply Rat.natCast_le_natCast.mp
  unfold prize at k;grind

theorem Good.advance (h : c.Good) {x y : Rat} (n : 0≤x) (k : x≤y) :
    c.rank (c.place x) ≤ c.rank (c.place y) :=
  h.last (h.clock n).1 (Rat.le_trans (h.clock n).2 k)

theorem Good.latest (h : c.Good) {i : C} (m : c.live i=true) :
    c.rank i≤c.rank c.late := h.last m (h.unit i).2

theorem Good.start (h : c.Good) {x : Rat} {i : C} (p : 0≤x)
    (k : c.rank i≤c.rank (c.place x)) : c.left i≤x :=
  Rat.le_trans (h.mono k) (h.clock p).2

theorem Good.distinct (h : c.Good) {i j : C} (e : c.rank i=c.rank j) : i=j := by
  have f (v) : c.labels[c.rank v]?=some v := by
    have k := List.idxOf_lt_length_of_mem (h.full v)
    rw [rank,List.getElem?_eq_getElem k,List.getElem_idxOf k]
  exact Option.some.inj ((f i).symm.trans (by rw [e];exact f j))

theorem Good.sorted (h : c.Good) : c.labels.Pairwise (fun i j => c.rank i<c.rank j) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j p q t
  rw [rank,rank,h.clean.idxOf_getElem,h.clean.idxOf_getElem]
  exact t

end Axis
namespace Color.System
variable {C V : Type} [DecidableEq C] (s : System C V)
def axis (b : C → Bool) : Axis C := ⟨s.labels,s.seed,b,s.moment⟩
variable {s}
theorem Schedule.axis {b : C → Bool} (h : s.Schedule) (base : b s.seed=true)
    (zero : s.moment s.seed=0) : (s.axis b).Good :=
  ⟨h.data.labels_full,h.data.labels_clean,base,zero,
    fun i => ⟨(h.time i).1,by
      have := (h.time i).2;have := h.funded i;change s.moment i≤1;grind⟩,fun k => h.mono k⟩

end Color.System
end Offline2087
