import Candidate.Offline2087.ArcClock
namespace Offline2087
open OnlineRTSP OnlineRTSP.Network Quota

abbrev Paint (C V : Type) := C → Graph V
namespace Paint
variable {C V : Type} (c : Axis C) (d : Space V) (ports : C → List V)
    (g f : Paint C V)
def append : Paint C V := fun i => g i ++ f i
def shown (i : C) (x : V) := x ∈ ports i ∨ x ∈ vertices (g i)
def added (i : C) (x : V) := x ∈ vertices (g i)
def blank : Paint C V := fun _ => []
def closed (v : V) (u : List V) := Network.moves v (u++[v])
def loopAt [DecidableEq C] (i : C) (v : V) (u : List V) : Paint C V :=
  fun j => if i=j then closed v u else []

theorem paid (v : V) (u : List V) :
    sumOn (closed v u) (fare d)=via d v v u := rfl
theorem inside (v : V) (u : List V) {x : V} (m : x ∈ v::u) :
    x ∈ vertices (closed v u) := by
  apply source_in
  rw [Quota.sources,closed,Network.sources];exact m

section
variable [DecidableEq V]
structure Loops : Prop where
  localRoot : ∀ i, Packed (ports i) (g i)
  active : ∀ i, c.live i=false → g i=[]

theorem excursion {v : V} {u : List V} {H : List V} (m : v ∈ H) : Packed H (closed v u) := by
  apply Excursion.packed
  refine ⟨⟨v,m,?_⟩⟩
  have t := trail_moves v (u++[v])
  rw [endpoint_join,show endpoint (endpoint v u) [v]=v by rfl] at t
  exact t

variable {c g f ports}
theorem Loops.extend (p : Loops c ports g) (q : Loops c ports f) :
    Loops c ports (append g f) := by
  refine ⟨fun i => (p.localRoot i).append (q.localRoot i),?_⟩
  intro i h;rw [append,p.active i h,q.active i h,List.nil_append]

theorem loopAt_ok [DecidableEq C] {i : C} {v : V} (m : c.live i=true) (p : v ∈ ports i)
    (u : List V) : Loops c ports (loopAt i v u) := by
  constructor
  · intro j;unfold loopAt;split
    · next h => subst j;exact excursion p
    · exact ⟨fun _ => rfl,fun _ _ _ _ k => False.elim (by contradiction)⟩
  · intro j h;unfold loopAt;split <;> grind
end

variable [DecidableEq C]
def fee (i : C) := sumOn (g i) (fare d)
def bill (i : C) := sumOn c.labels (fun j => if c.rank i≤c.rank j then fee d g j else 0)
theorem append_bill (i : C) : bill c d (append g f) i=bill c d g i+bill c d f i := by
  unfold bill fee append
  rw [←sumOn_add];apply sumOn_congr;intro j _
  rw [sum_append];split <;> grind

variable {c g f ports}
theorem time_fee (h : c.Good) (i j : C) (v : V) (l : List V) :
    bill c d (loopAt j v l) i=if c.rank i≤c.rank j then via d v v l else 0 := by
  unfold bill
  rw [←Payment.sum_one h.clean (h.full j)
    (fun k => if c.rank i≤c.rank k then via d v v l else 0)]
  apply sumOn_congr
  intro k _
  by_cases e : j=k
  · rw [fee,loopAt,ite_eq_left e,paid,ite_eq_left e]
  · rw [fee,loopAt,ite_eq_right e,ite_eq_right e]
    split <;> exact rfl
end Paint

namespace Orbit
variable {C V : Type} [DecidableEq C]
def rides (c : Axis C) (o : C → V) (l : List (VisitAt V)) : Paint C V :=
  fun j => if c.live j then Paint.closed (o j) (walk c l j) else []

variable {c : Axis C} {l : List (VisitAt V)} {o : C → V} {p : C → List V}
theorem rides_ok [DecidableEq V] (h : ∀ i, c.live i=true → o i ∈ p i) :
    Paint.Loops c p (rides c o l) := by
  constructor
  · intro i
    unfold rides;split
    · next t => exact Paint.excursion (h i t)
    · exact ⟨fun _ => rfl,fun _ _ _ _ k => False.elim (by contradiction)⟩
  · intro i m;simp [rides,m]

theorem rides_show (h : c.Good) {v : VisitAt V} (m : v ∈ l) (u : 0≤v.2) (o : C → V) :
    v.1 ∈ vertices (rides c o l (c.place v.2)) := by
  rw [rides,ite_eq_left (h.clock u).1]
  exact Paint.inside _ _ (.tail _ (List.mem_map.mpr ⟨v,on_arc.mpr ⟨m,rfl⟩,rfl⟩))

theorem rides_bill {d : Space V} {D ρ : Rat} (dia : Diameter d D) (pos : 0<ρ)
    (sorted : lined d ρ l) (root : C → V) (live : c.Good) (i : C)
    {a b : Rat} (nn : 0≤a) (interval : ∀ v ∈ l, a≤v.2 ∧ v.2≤b) :
    Paint.bill c d (rides c root l) i ≤
      (c.labels.length:Rat)*(2*D)+ρ*max 0 (b-max a (c.left i)) := by
  apply Rat.le_trans _ (clock_fee dia pos sorted root live i nn interval)
  apply sumOn_mono
  intro j _
  unfold Paint.fee rides cost
  split
  · split
    · exact Rat.le_refl
    · change (0:Rat) ≤ _
      exact nn_sum (l:=Network.moves (root j) (walk c l j++[root j])) (f:=fare d) (fun _ _ => d.pos ..)
  · exact Rat.le_refl
end Orbit
end Offline2087
