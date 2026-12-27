import Candidate.Offline2087.Blocker
import Candidate.BitMinCut

/-! A minimum cut with prescribed endpoint sides. Conflicting prescriptions
are rejected, not silently contracted into one node. -/
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota

structure Pins (V : Type) where
  hi : List V
  lo : List V
  left : V
  right : V

namespace Pins
variable {V : Type} (p : Pins V)
def obeys (S : Side V) :=
  (∀ x ∈ p.hi, S x=true) ∧ (∀ x ∈ p.lo, S x=false)
def valid := p.left ∈ p.hi ∧ p.right ∈ p.lo
variable [DecidableEq V]
def conflict := p.hi.any (fun x => decide (x ∈ p.lo))
def point (x : V) := if x ∈ p.hi then p.left else if x ∈ p.lo then p.right else x
def push (S : Side V) : Side V := fun v => S (p.point v)
def contracted : Join.Instance V (Edge V) :=
  ⟨fun e => (p.point e.1,p.point e.2),[]⟩
def side (vs : List V) (z : Cap V) := p.push
  (Stored.mincut vs (Network.complete vs) p.contracted z p.left p.right)

theorem consistent {S : Side V} (h : p.obeys S) : p.conflict=false := by
  apply List.any_eq_false.mpr
  intro v m e
  have := h.1 _ m;have := h.2 v (of_decide_eq_true e);grind

theorem push_eq {S : Side V} (k : p.valid) (h : p.obeys S) : p.push S=S := by
  funext x
  rw [push,point]
  split
  · next m => rw [h.1 _ k.1,h.1 _ m]
  · split
    · next m => rw [h.2 _ k.2,h.2 _ m]
    · rfl

theorem cost_eq (vs : List V) (z : Cap V) (S : Side V) :
    Cut.cost p.contracted (Network.complete vs) z S=undirected vs z (p.push S) := rfl

theorem best {vs : List V} {o : V} {z : Cap V} {r : V → Rat} (h : Valid vs o z r)
    (k : p.valid) (n : p.conflict=false) :
    p.obeys (p.side vs z) ∧ ∀ S, p.obeys S → cut vs z (p.side vs z) ≤ cut vs z S := by
  have dis (x) (u : x ∈ p.lo) : x ∉ p.hi := by
    intro f;exact List.any_eq_false.mp n x f (decide_eq_true u)
  have ne : p.left≠p.right := fun t => dis p.right k.2 (t ▸ k.1)
  have ok : Cut.Finds (Cut.cost p.contracted (Network.complete vs) z)
      (Stored.mincut vs (Network.complete vs) p.contracted z) := by
    rw [Stored.mincut_eq _ _ _ h.full]
    exact Flow.rational_finder h.full _ (fun _ _ => h.nn _)
  obtain ⟨l,u,c⟩ := ok _ _ ne
  constructor
  · constructor
    · intro x m;rw [side,push,point,ite_eq_left m];exact l
    · intro x m;rw [side,push,point,ite_eq_right (dis x m),ite_eq_left m];exact u
  · intro S m
    have e := c S (m.1 _ k.1) (m.2 _ k.2)
    rw [cost_eq,cost_eq,p.push_eq k m,h.twice,h.twice] at e
    exact Rat.le_of_mul_le_mul_left e (by decide)

end Pins

variable {V : Type} [DecidableEq V]

def fixSides (o p a b v : V) (t : Bool) : Pins V :=
  ⟨[a,b,if t then v else o],[p,if t then o else v],a,p⟩

omit [DecidableEq V] in
theorem fix_ok (o p a b v : V) (t : Bool) : (fixSides o p a b v t).valid :=
  ⟨.head _,.head _⟩

omit [DecidableEq V] in
theorem fix_iff (o p a b v : V) (S : Side V) :
    (∃ t, (fixSides o p a b v t).obeys S) ↔ shore a p b S ∧ S v ≠ S o := by
  simp only [Bool.exists_bool,fixSides,Pins.obeys,List.forall_mem_cons,
    Bool.false_eq_true,ite_false,ite_true,shore]
  grind

abbrev Probe (V : Type) := V × Bool
def allProbes (vs : List V) : List (Probe V) := vs.flatMap fun v => [(v,true),(v,false)]
def usable (o p a b : V) (q : Probe V) :=
  !((fixSides o p a b q.1 q.2).conflict)
def slack (vs : List V) (o p a b : V) (z : Cap V) (r : V → Rat) (q : Probe V) :=
  cut vs z ((fixSides o p a b q.1 q.2).side vs z)-r q.1
def costs (vs : List V) (o p a b : V) (z : Cap V) (r : V → Rat) :=
  ((allProbes vs).filter (usable o p a b)).map (slack vs o p a b z r)
variable {vs : List V} {o p a b : V} {z : Cap V} {r : V → Rat}

theorem cheapest_slack (h : Valid vs o z r) {S : Side V}
    (m : shore a p b S) {v : V} (n : S v≠S o) :
    ∃ w ∈ costs vs o p a b z r, w ≤ cut vs z S-r v := by
  obtain ⟨t,f⟩ := (fix_iff o p a b v S).mpr ⟨m,n⟩
  let P := fixSides o p a b v t
  have k := (P.best h (fix_ok ..) (P.consistent f)).2 S f
  have b₁ : (v,t) ∈ allProbes vs :=
    List.mem_flatMap.mpr ⟨v,h.full _,by cases t <;> simp⟩
  have b₂ : usable o p a b (v,t)=true := by
    change (!P.conflict)=true;rw [P.consistent f];rfl
  refine ⟨slack vs o p a b z r (v,t),List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨b₁,b₂⟩,rfl⟩,?_⟩
  change cut vs z (P.side vs z)-r v ≤ _
  grind

theorem exact_slack (h : Valid vs o z r) {w : Rat} (q : w ∈ costs vs o p a b z r) :
    ∃ S v, shore a p b S ∧ S v≠S o ∧ w=cut vs z S-r v := by
  obtain ⟨⟨x,y⟩,m,rfl⟩ := List.mem_map.mp q
  have t := (List.mem_filter.mp m).2
  let P := fixSides o p a b x y
  change (!P.conflict)=true at t
  have v := (P.best h (fix_ok ..) (by grind)).1
  have s := (fix_iff o p a b x (P.side vs z)).mp ⟨y,v⟩
  exact ⟨_,_,s.1,s.2,rfl⟩
end Offline2087.Split
