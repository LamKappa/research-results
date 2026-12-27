import Candidate.Offline2087.TurnChoice

namespace Offline2087.Town
open OnlineRTSP OnlineRTSP.Network Quota Island
variable {C V : Type} [DecidableEq C] [DecidableEq V] (b : Town C V)
def Served (w : Paint C V) (v : V) :=
  ∃ i, b.live i=true ∧ b.number v≤b.axis.rank i ∧ v ∈ offered b.marks w i
structure Complete (w : Paint C V) (Z : Rat) : Prop where
  good : Paint.Loops b.axis b.marks w
  served : ∀ v, b.Served w v
  bill : ∀ i, b.axis.left i + Paint.bill b.axis b.d w i≤Z

variable {b} {p q : Paint C V} {x : V}
omit [DecidableEq V] in
theorem Served.left (h : b.Served p x) (q : Paint C V) : b.Served (Paint.append p q) x := by
  obtain ⟨i,m,n,u⟩ := h
  refine ⟨i,m,n,?_⟩
  rcases List.mem_append.mp u with u|u
  · exact List.mem_append_left _ u
  · exact List.mem_append_right _ (vertices_monotone (List.subset_append_left ..) u)

omit [DecidableEq V] in
theorem Served.right (h : b.Served p x) (q : Paint C V) : b.Served (Paint.append q p) x := by
  obtain ⟨i,m,n,u⟩ := h
  refine ⟨i,m,n,?_⟩
  rcases List.mem_append.mp u with u|u
  · exact List.mem_append_left _ u
  · exact List.mem_append_right _ (vertices_monotone (List.subset_append_right ..) u)

theorem Complete.weaken {a c : Rat} (h : b.Complete p a) (k : a≤c) : b.Complete p c :=
  ⟨h.good,h.served,fun i => Rat.le_trans (h.bill i) k⟩
end Offline2087.Town

namespace Offline2087.Roll
open OnlineRTSP OnlineRTSP.Network Quota Color Channel Circle Island
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {r : Roll C V} {t : Cell} {i : C} {x : V} {e : Edge V}
    {g : Paint C V} {claim : V → C} {l : C → List V}

def forest (r : Roll C V) := r.select.2++r.select.2
def attach (r : Roll C V) :=
  Island.extend r.b.axis r.b.marks (r.stages r.select.1) r.forest r.central
def output (r : Roll C V) := Paint.append r.prior r.attach
def reserve (r : Roll C V) := r.slack + r.extra + (r.b.axis.labels.length:Rat)*(2*r.b.D)

theorem Long.attach (h : r.Long) (p : r.Compared g claim) :
    Paint.Loops r.b.axis r.b.marks r.attach ∧
    (∀ v, r.central v=true → r.b.Served r.attach v) ∧
    ∀ i, Paint.bill r.b.axis r.b.d r.attach i ≤ Paint.bill r.b.axis r.b.d (r.stages r.select.1) i +
      2*sumOn r.select.2 (fare r.b.d) := by
  have go := Orbit.rides_ok (l:=r.adjust r.select.1) (c:=r.b.axis) h.good.present
  have u := (h.returned p).2.2
  let active := r.central
  have t : Found r.b.axis r.b.marks (r.stages r.select.1) r.forest active r.b.first := by
    intro x m
    obtain ⟨j,⟨a,y,k,f⟩,l⟩ := u.1 x m
    exact ⟨j,⟨a,y,k,f.more (List.subset_append_left ..)⟩,l⟩
  have loc (e) (m : e ∈ r.forest) : active e.1=true ∧ active e.2=true :=
    u.2 e ((List.mem_append.mp m).elim id id)
  have z : ConstantOn active r.forest := fun e m => (loc e m).1.trans (loc e m).2.symm
  have even : Network.even r.forest := fun v => by rw [forest,odd_join];simp
  refine ⟨t.closed h.good.axis z even go,fun x m => t.served h.good.axis z (x:=x) m,?_⟩
  intro i
  rw [Roll.attach,Island.extend,Paint.append_bill]
  apply Rat.add_le_add_left.mpr
  have v := bill_le r.b.d r.b.marks (r.stages r.select.1) r.forest active h.good.axis i
  have e : part r.forest active=r.forest := List.filter_eq_self.mpr (fun e m => (loc e m).1)
  rw [e,forest,sum_append] at v
  exact Rat.le_trans v (by grind)

theorem clock_total {u p s h e v x D f F : Rat}
    (a : p ≤ max 0 (s-u)+e)
    (b : v ≤ D+(h-max 0 (u-s))+x)
    (c : f≤F) {m : Rat} (k : m≤v+2*f) :
    u+(p+m)≤s+h+2*F+(e+x+D) := by grind

theorem Long.output (h : r.Long) (p : r.Compared g claim) :
    r.b.Complete r.output (r.s+r.h+2*r.limit+r.reserve) := by
  obtain ⟨g',a,y⟩ := h.attach p
  have z := h.returned p
  refine ⟨h.priorOK.extend g',?_,?_⟩
  · intro v
    by_cases u : r.central v=true
    · exact (a v u).right r.prior
    · have q : r.b.Served r.prior v := h.early v (by grind)
      exact q.left r.attach
  · intro i
    have t := h.paid i
    have m := h.ride z.1 i
    have k := y i
    have q : sumOn r.select.2 (fare r.b.d) ≤ r.limit := z.2.1
    rw [Roll.output,Paint.append_bill,reserve]
    exact clock_total t m q k

theorem Long.limit_eq (h : r.Long) :
    2*r.limit=(1-r.s)*(1-r.s)/r.h := by
  have p : 0<2*r.h := by have := h.pos;grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ h.pos <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt h.pos)] <;>
    have k : r.limit*(2*r.h)=(1-r.s)*(1-r.s) := Rat.div_mul_cancel (Rat.ne_of_gt p) <;> grind

end Offline2087.Roll
