import Candidate.TrueOutlay
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}
variable {served selected pre own P Q post pure delayed : List V} {tag : V→Bool}
    {trial : V→List V × List V} {mark : V→Rat} {stamp : V→Rat} {i j : V} {J : Nat}
variable {need : V→List V}

variable {tasks : V→Task V} {endAt : V}

def handover (A distance : Rat) (X : List V) (tasks : V→Task V) :=
  A+distance+workOf tasks X

theorem order_sum (all : X.Nodup) (inc : pre⊆X) (nd : pre.Nodup)
    {f : V→Rat} (nn : ∀ v∈X,0≤f v) : sumOn pre f≤sumOn X f := by
  rw [←sum_perm (Join.use_bits all nd inc),Join.sum_mask,Join.bill]
  apply sumOn_mono
  intro i m
  rw [Join.chooseOn];split
  · exact Rat.le_refl
  · exact nn i m

theorem order_jobs (all : X.Nodup) (inc : pre⊆X) (nd : pre.Nodup)
    {f : V→List V} (empty : ∀ v∈X,v∉pre → f v=[]) :
    (pre.flatMap f).Perm (X.flatMap f) := by
  have h := (Join.use_bits all nd inc).symm.flatMap_right f
  have t : (X.filter fun v => decide (v∈pre)).flatMap f=X.flatMap f := by
    clear h all inc
    induction X with
    | nil => rfl
    | cons x l ih =>
      have q := ih (fun v m => empty v (.tail _ m))
      by_cases e : x∈pre
      · simp [e,q]
      · simp [e,q,empty x (.head _) e]
  rw [t] at h
  exact h

structure Phase (d : Space V) (X pre : List V) (tasks : V→Task V)
    (o j : V) (r : V→Rat) (time L : Rat) : Prop where
  once : X.Nodup
  localSites : pre⊆X
  unique : pre.Nodup
  reserved : via d o j pre≤L
  ready : AtEach d r tasks o time pre
  budget : ∀ x∈X,0≤(tasks x).2
  absent : ∀ x∈X,x∉pre → (tasks x).1=[]

omit [DecidableEq V] in
theorem Phase.starts (p : Phase d X pre tasks o j r time L) :
    time+d.d o j≤handover time L X tasks := by
  have a : d.d o j≤L := by
    have k := Network.direct d o (pre++[j])
    rw [Route.via_endpoint] at k
    exact Rat.le_trans k p.reserved
  have q : 0≤workOf tasks X := nn_sum p.budget
  unfold handover;grind

theorem Phase.closes (p : Phase d X pre tasks o j r time L) :
    let k := column d tasks j o time pre
    Drive.Runs d r o time k.2 j (handover time L X tasks) ∧
      (Drive.done k.2).Perm (X.flatMap (fun x => (tasks x).1)) := by
  intro k
  refine ⟨(p.ready.runs j).finishes ?_,?_⟩
  · have x : workOf tasks pre≤workOf tasks X := order_sum p.once p.localSites p.unique p.budget
    have y := p.reserved
    rw [column_cost,handover];grind
  · unfold k;rw [column_done]
    exact order_jobs p.once p.localSites p.unique p.absent

end OnlineRTSP.Advance

