import StaticCore.NullDirection
namespace OnlineRTSP.Join
open Network

variable {V E : Type}

structure Facet (E : Type) where
  support : Mask E
  minimum : Rat

def Satisfies (l : List E) (forms : List (Facet E)) (x : E → Rat) :=
  ∀ a ∈ forms, a.minimum ≤ bill l a.support x

def Preserves (l : List E) (forms : List (Facet E)) (x h : E → Rat) :=
  ∀ a ∈ forms, bill l a.support x=a.minimum → bill l a.support h=0

def slackCount (l : List E) (forms : List (Facet E)) (x : E → Rat) :=
  (forms.filter (fun a => decide (a.minimum < bill l a.support x))).length

def variableBound [DecidableEq E] (e : E) : Facet E := ⟨point e,0⟩
def partitionBound (p : Instance V E) (c : Mask V) : Facet E := ⟨cross p c,1⟩
def system [DecidableEq E] [DecidableEq V] (vs : List V) (p : Instance V E) (l : List E) :=
  l.map variableBound ++ ((allMasks vs).filter (rhs p)).map (partitionBound p)

variable [DecidableEq E] {l : List E} {w x h : E → Rat}

theorem singleton_bill (nd : l.Nodup) {e : E} (m : e ∈ l) (f : E → Rat) :
    bill l (point e) f=f e := by
  rw [pop_cost m]
  have t : bill (l.erase e) (point e) f=0 := by
    refine Eq.trans ?_ (all_zero (l.erase e))
    exact sumOn_congr _ (fun i mi => by simp [chooseOn,point,gone nd m i mi])
  rw [t,Rat.add_zero];simp [chooseOn,point]

variable [DecidableEq V] {vs : List V} {p : Instance V E}

theorem variable_mem (vs : List V) (p : Instance V E) {e : E} (m : e ∈ l) :
    variableBound e ∈ system vs p l := List.mem_append.mpr (.inl (List.mem_map_of_mem m))

theorem from_system (full : ∀ i, i ∈ vs) (nd : l.Nodup) :
    Feasible p l x ↔ Satisfies l (system vs p l) x := by
  constructor
  · intro h a m
    rcases List.mem_append.mp m with k|k
    · obtain ⟨i,t,rfl⟩ := List.mem_map.mp k
      change 0 ≤ bill l (point i) x
      rw [singleton_bill nd t];exact h.nn i t
    · obtain ⟨c,t,rfl⟩ := List.mem_map.mp k
      exact h.odd c (List.mem_filter.mp t).2
  · intro u
    constructor
    · intro i m
      have b := u (variableBound i) (variable_mem vs p m)
      change 0 ≤ bill l (point i) x at b
      rwa [singleton_bill nd m] at b
    · intro c e
      have hit := u (partitionBound p c) (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨mask_universe full c,e⟩,rfl⟩)))
      exact hit

theorem stationary (full : ∀ i, i ∈ vs) (nd : l.Nodup)
    (ok : Feasible p l x) (pos : ∀ i ∈ l, 0 < x i)
    (no : ∀ c, Tight p l x c → ¬BothSides p l c)
    (direction : kernelVector l (binding p l x vs) (incidentRow p) h) :
    Preserves l (system vs p l) x h := by
  intro a m eq
  rcases List.mem_append.mp m with k|k
  · obtain ⟨i,t,rfl⟩ := List.mem_map.mp k
    change bill l (point i) x=0 at eq
    rw [singleton_bill nd t] at eq
    have z := pos i t;grind
  · obtain ⟨c,t,rfl⟩ := List.mem_map.mp k
    have hit : Tight p l x c := ⟨(List.mem_filter.mp t).2,eq⟩
    obtain ⟨i,ii,e⟩ := all_single ok pos hit (no c hit)
    have exactRow := direction.2 i (List.mem_filter.mpr ⟨full i,ii⟩)
    rw [incident_eq] at exactRow
    refine Eq.trans ?_ exactRow
    apply sumOn_congr
    intro j u;unfold chooseOn partitionBound;rw [e j u]

end OnlineRTSP.Join
