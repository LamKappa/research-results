import Candidate.Offline2087.Revisit
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

variable {C V : Type} [DecidableEq C] [DecidableEq V] (r : Roll C V) (u : Tape V)
def mark (x : V) (t : Circle.Cell) :=
  Circle.atPhase r.h (Orbit.moment r.visits x) t
def lateFee (i : ArcId V) := peak r.b u (orient i).2
def flag (t : Circle.Cell) (i : ArcId V) :=
  decide (r.s<lateFee r u i ∧ mark r (orient i).2 t+r.s<lateFee r u i)
def branch (t : Circle.Cell) :=
  (u.filter (flag r u t)).map orient
def reserveGraph (t : Circle.Cell) := branch r u t ++ r.b.tree

variable {r u} {x y : V} {t : Circle.Cell}

theorem punctual (h : r.Long) (handled : t∈r.cells) (m : r.central y=true)
    (z : r.b.release x ≤ mark r y t+r.s) :
    ∃ i, r.b.live i=true ∧ r.b.number x≤r.b.axis.rank i ∧
      y∈Island.offered r.b.marks (r.stages t) i := by
  have n : 0≤mark r y t := by
    have a := Circle.mid_range (u:=t) (l:=r.mesh) h.pos handled
    have v := h.orbit.range _ (h.whereAt m)
    exact (Circle.wrap_range v.1 v.2 (Rat.le_of_lt a.1) a.2).1
  have e : r.delay (r.b.first x) ≤ mark r y t := by
    change max 0 (r.b.release x-r.s) ≤ _;grind
  have k := h.actual handled m (h.good.priority x) e
  rw [Recovery.usable_iff] at k
  obtain ⟨i,_,a,v,p⟩ := k
  have c : (r.caseOf t).project y=y := ite_eq_left m
  rw [c] at p;exact ⟨i,a,v,p⟩

theorem viaPort (h : r.Base) {x : V} (p : x∈r.b.sys.ports) :
    Linked r.b.tree x r.home := by
  have k : r.home∈r.b.sys.ports := h.good.includes _ h.here
  intro S stable
  cases e : S r.b.sys.root with
  | true =>
    have u := h.good.bridge S (fun _ m => by rw [List.mem_singleton.mp m];exact e) stable
    exact (u _ p).trans (u _ k).symm
  | false =>
    have u := h.good.bridge (fun v => !S v) (fun _ m => by rw [List.mem_singleton.mp m,e];rfl)
      (fun e m => by dsimp only;rw [stable e m])
    have := u _ p;have := u _ k;grind

theorem tree_access (h : r.Long) (d : Useful r u) (m : t∈r.cells) :
    Found r.b.axis r.b.marks (r.stages t) (reserveGraph r u t) r.central r.b.first := by
  intro x k
  let G := reserveGraph r u t
  let P := fun y => ∃ i, Has r.b.axis r.b.marks (r.stages t) G y i ∧
    r.b.number x≤r.b.axis.rank i
  have quick (y : V) (a : r.central y=true) (w : r.b.release x≤mark r y t+r.s) :
      P y := by
    obtain ⟨i,l,j,p⟩ := punctual h m a w
    exact ⟨i,⟨l,y,p,Linked.refl _ _⟩,j⟩
  by_cases paid : r.s<r.b.release x
  · let Q := fun y => below (u.map orient) y x=true → P y
    suffices Q x from this (here ..)
    apply d.original x paid
    · intro y b _
      exact ⟨r.b.axis.late,⟨h.latest,r.home,List.mem_append_left _ h.here,
        (viaPort h.toBase b).more (List.subset_append_right ..)⟩,h.good.axis.latest (h.good.priority _)⟩
    · intro i a prev reach
      have z : r.b.release x ≤ lateFee r u i := under h.good reach
      have y := d.live i a (show r.s<lateFee r u i by grind)
      by_cases now : r.b.release x ≤ mark r (orient i).2 t+r.s
      · exact quick _ y.2 now
      have old : below (u.map orient) (orient i).1 x=true :=
        lower_closure (fun _ k => k) (going (x:=(orient i).1) (y:=(orient i).2)
          (List.mem_map.mpr ⟨i,a,rfl⟩) _ (here ..)) reach
      have q : flag r u t i=true := decide_eq_true (by grind)
      have e : orient i∈G :=
        List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨a,q⟩,rfl⟩)
      obtain ⟨j,⟨o,v,n,c⟩,d₀⟩ := prev old
      exact ⟨j,⟨o,v,n,(joined e).symm.trans c⟩,d₀⟩
  · have a := Circle.mid_range (u:=t) (l:=r.mesh) h.pos m
    have b := h.orbit.range _ (h.whereAt k)
    have z : 0≤mark r x t := (Circle.wrap_range b.1 b.2 (Rat.le_of_lt a.1) a.2).1
    exact quick _ k (by grind)
end Offline2087.Follow
