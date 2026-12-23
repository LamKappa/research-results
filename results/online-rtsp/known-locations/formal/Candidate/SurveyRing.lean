import Candidate.RefillAllowance
import Candidate.PostedPrices
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}


def inspect (pool : List V) (o : V) (left : List V) (r : V → Rat) (time : Rat) :=
  Geo.notReady pool r time o left

def quote (d : Space V) (pool : List V) (o : V) (left : List V) (r : V → Rat) (time : Rat) :=
  Price.mu pool (inspect pool o left r time) d

theorem inspect_iff (full : ∀ v, v ∈ pool) :
    x ∈ inspect pool o left r time ↔ x=o ∨ x ∈ left ∧ time<r x := by
  simp [inspect,Geo.notReady,full]

theorem view (full : ∀ v, v ∈ pool) (nd : pool.Nodup) (clean : left.Nodup)
    (off : o ∉ left) (r : V → Rat) (time : Rat) :
    Rest o pool (inspect pool o left r time) left := by
  refine ⟨full,nd,(inspect_iff full).mpr (.inl rfl),nd.filter _,clean,off,?_⟩
  intro x m
  exact List.mem_cons.mpr (((inspect_iff full).mp m).imp_right And.left)

theorem same_inspect {r' : V → Rat} (same : ∀ x, time<r x ↔ time<r' x) :
    inspect pool o left r time=inspect pool o left r' time :=
  Geo.same_ready same .. 

theorem Split.authorized (full : ∀ v, v ∈ pool)
    (p : Split d o pool vs (inspect pool o left r time) left kind q plan) :
    Excursion.Duties left (Geo.laterThan r time) plan := by
  refine ⟨p.order,?_⟩
  intro x m
  have l := p.order.subset (List.mem_append_left _ m)
  have n := p.early x m
  exact decide_eq_false (fun h => n ((inspect_iff full).mpr (.inr ⟨l,h⟩)))

def fixedPlan (d : Space V) (pool : List V) (o : V) (left : List V)
    (kind : Bool) (q : Rat) (r : V → Rat) (time : Rat) :=
  offer d kind o pool (inspect pool o left r time) left q

structure Standing (pool vs left : List V) (o : V) : Prop where
  full : ∀ x, x ∈ pool
  distinct : pool.Nodup
  active : left.Nodup
  separate : o ∉ left
  root : o ∈ vs
  inside : left ⊆ vs

omit [DecidableEq V] in
theorem Standing.after (h : Standing pool vs left o) {v : V → Bool} (e : Excursion.Duties left v plan) :
    Standing pool vs plan.2 o := by
  have sub : plan.2 ⊆ left := fun _ m => e.partition.subset (List.mem_append_right _ m)
  exact ⟨h.full,h.distinct,(List.nodup_append.mp (e.partition.symm.nodup h.active)).2.1,
    fun p => h.separate (sub p),h.root,List.Subset.trans sub h.inside⟩

theorem Standing.survey (h : Standing pool vs left o) (r : V → Rat) (time : Rat) :
    Rest o pool (inspect pool o left r time) left := view h.full h.distinct h.active h.separate r time

theorem Standing.measured (h : Standing pool vs left o) (d : Space V) (r : V → Rat) (time : Rat) :
    0 ≤ quote d pool o left r time ∧ quote d pool o left r time ≤ via d o o left :=
  ⟨nonneg_price (h.survey r time) d,limited_cost (h.survey r time) d⟩

theorem Standing.turn (h : Standing pool vs left o) (d : Space V) (kind : Bool)
    (nn : 0 ≤ q) (lim : q ≤ 1) (r : V → Rat) (time : Rat) :
    Split d o pool vs (inspect pool o left r time) left kind q (fixedPlan d pool o left kind q r time) :=
  price_offer (h.survey r time) d nn lim kind h.root h.inside

end OnlineRTSP.Refill
