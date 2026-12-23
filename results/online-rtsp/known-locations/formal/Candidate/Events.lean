import Candidate.CellMotion
namespace OnlineRTSP.Geo
open Network

def cart {A B : Type} (a : List A) (b : List B) := a.flatMap fun x => b.map (Prod.mk x)

theorem cart_mem {A B : Type} {a : List A} {b : List B} {p : A × B} :
    p ∈ cart a b ↔ p.1 ∈ a ∧ p.2 ∈ b := by
  cases p;simp [cart,List.mem_flatMap,List.mem_map]

theorem cart_length {A B : Type} (a : List A) (b : List B) :
    (cart a b).length=a.length*b.length :=
  flat_size _ _ _ (by intro;simp)

variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}


def touch (d : Space V) (s : Stage V) (p : Ball V × Ball V) :=
  decide (s.rep p.1 ≠ s.rep p.2) &&
    decide (d.d p.1.1 p.2.1 ≤ s.rad p.1+s.rad p.2)

def hit (d : Space V) (s : Stage V) (p : Ball V × V) :=
  decide (s.rad p.1 < d.d p.1.1 p.2)

def delayPair (d : Space V) (se : List (Ball V)) (s : Stage V) (T : Rat)
    (p : Ball V × Ball V) :=
  if s.rep p.1=s.rep p.2 then T-s.time
  else max 0 ((d.d p.1.1 p.2.1 - s.rad p.1 - s.rad p.2)/(speed se s p.1+speed se s p.2))

def delayPoint (d : Space V) (se : List (Ball V)) (s : Stage V) (T : Rat)
    (p : Ball V × V) :=
  if hit d s p then (d.d p.1.1 p.2 - s.rad p.1)/speed se s p.1 else T-s.time

def pairTimes (d : Space V) (se : List (Ball V)) (s : Stage V) (T : Rat) :=
  (cart se se).map (delayPair d se s T)

def pointTimes (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :=
  (cart se pool).map (delayPoint d se s T)

def delay (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :=
  cheapest id (T-s.time) (pairTimes d se s T++pointTimes d pool se s T)

def closing (d : Space V) (se : List (Ball V)) (s : Stage V) :=
  (cart se se).find? (touch d s)

def byNumber (pool : List V) (s : Stage V) (p : Ball V × Ball V) :=
  if pool.idxOf (s.rep p.1).1 ≤ pool.idxOf (s.rep p.2).1 then p else (p.2,p.1)

def collision (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) :=
  (closing d se s).map (byNumber pool s)

def resolve (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) :=
  match collision d pool se s with
  | none => s
  | some (i,j) => absorb s i j

def tick (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :=
  resolve d pool se (inflate se s (delay d pool se s T))

theorem touch_iff (p : Ball V × Ball V) :
    touch d s p=true ↔ s.rep p.1≠s.rep p.2 ∧ d.d p.1.1 p.2.1 ≤ s.rad p.1+s.rad p.2 := by
  simp [touch]

theorem close_spec {v} (h : closing d se s=some v) :
    v.1 ∈ se ∧ v.2 ∈ se ∧ s.rep v.1≠s.rep v.2 ∧ d.d v.1.1 v.2.1 ≤ s.rad v.1+s.rad v.2 := by
  have t := cart_mem.mp (List.mem_of_find?_eq_some h)
  exact ⟨t.1,t.2,(touch_iff _).mp (List.find?_some h)⟩

theorem collision_spec {v} (h : collision d pool se s=some v) :
    v.1 ∈ se ∧ v.2 ∈ se ∧ s.rep v.1≠s.rep v.2 ∧
      d.d v.1.1 v.2.1 ≤ s.rad v.1+s.rad v.2 ∧
      pool.idxOf (s.rep v.1).1 ≤ pool.idxOf (s.rep v.2).1 := by
  obtain ⟨p,m,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a,b,ne,c⟩ := close_spec m
  rw [byNumber]
  split
  · exact ⟨a,b,ne,c,by assumption⟩
  · exact ⟨b,a,Ne.symm ne,by dsimp only;rw [d.symm,Rat.add_comm];exact c,by dsimp only;omega⟩

theorem delay_cases (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :
    let z := delay d pool se s T
    z=T-s.time ∨
    (∃ p ∈ cart se se, delayPair d se s T p=z) ∨
    (∃ p ∈ cart se pool, delayPoint d se s T p=z) := by
  have a := cheapest_mem id (T-s.time) (pairTimes d se s T++pointTimes d pool se s T)
  simp only [List.mem_cons,List.mem_append,pairTimes,pointTimes,List.mem_map] at a
  exact a

theorem delay_limit (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat) :
    delay d pool se s T ≤ T-s.time :=
  cheapest_le id _ _ (.head _)

theorem delay_ltPair (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat)
    {p : Ball V × Ball V} (h : p ∈ cart se se) :
    delay d pool se s T ≤ delayPair d se s T p :=
  cheapest_le id _ _ (.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,h,rfl⟩)))

theorem delay_ltPoint (d : Space V) (pool : List V) (se : List (Ball V)) (s : Stage V) (T : Rat)
    {p : Ball V × V} (h : p ∈ cart se pool) :
    delay d pool se s T ≤ delayPoint d se s T p :=
  cheapest_le id _ _ (.tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨p,h,rfl⟩)))

theorem delay_pos (e : Basis pool se) (d : Space V) (le : s.time ≤ endTime) :
    0 ≤ delay d pool se s endTime := by
  rcases delay_cases d pool se s endTime with f|⟨p,_,m⟩|⟨p,g,m⟩
  · rw [f];grind
  · rw [←m,delayPair];split <;> grind
  · rw [←m,delayPoint]
    split
    · rename_i q
      have z := of_decide_eq_true q
      have r := e.speed_pos s (cart_mem.mp g).1
      apply Rat.le_of_mul_le_mul_right _ r
      rw [Rat.div_mul_cancel (Rat.ne_of_gt r)];grind
    · grind

theorem closedAt (e : Basis pool se) (h : Valid d se s) :
    Valid d se (resolve d pool se s) ∧ Later se s (resolve d pool se s) ∧
      (resolve d pool se s).time=s.time ∧ (resolve d pool se s).rad=s.rad := by
  rw [resolve];cases t : collision d pool se s with
  | none => exact ⟨h,Later.refl ..,rfl,rfl⟩
  | some p =>
    have ⟨x,y,n,q,_⟩ := collision_spec t
    exact ⟨h.absorb e x y n q,absorb_after h e _ _ x,rfl,rfl⟩

theorem tick_facts (e : Basis pool se) (h : Valid d se s) (le : s.time ≤ endTime) :
    let z := delay d pool se s endTime
    let t := tick d pool se s endTime
    Valid d se t ∧ Later se s t ∧ t.time=s.time+z ∧ t.time ≤ endTime ∧
      ∀ a, t.rad a=s.rad a+z*speed se s a := by
  have p := delay_pos e d le
  have r := closedAt e (h.inflate e p)
  have m := delay_limit d pool se s endTime
  refine ⟨r.1,(inflate_after se s p).trans r.2.1,r.2.2.1,?_,?_⟩
  · rw [tick,r.2.2.1];simp only [inflate];grind
  · intro a;rw [tick,r.2.2.2];rfl

end OnlineRTSP.Geo
