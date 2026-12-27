import Candidate.Offline2087.FlagBill
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

variable {C V : Type} [DecidableEq C] [DecidableEq V]
    {r : Roll C V} {t : Circle.Cell} {u : Tape V} {i : ArcId V}
    {g : Paint C V} {claim : V → C}


abbrev Trial (V : Type) := Circle.Cell × Graph V
def schedule (r : Roll C V) (p : Trial V) := Paint.append r.prior
  (Island.extend r.b.axis r.b.marks (r.stages p.1) (p.2++p.2) r.central)
def toll (r : Roll C V) (p : Trial V) := 2*sumOn p.2 (fare r.b.d)
def reuse (r : Roll C V) (u : Tape V) : Trial V :=
  let t := phaseAt r u
  (t,reserveGraph r u t)
def elected (r : Roll C V) (u : Tape V) :=
  if toll r r.select ≤ toll r (reuse r u) then r.select else reuse r u

structure Accessible (r : Roll C V) (p : Trial V) : Prop where
  phase : p.1 ∈ r.cells
  found : Found r.b.axis r.b.marks (r.stages p.1) p.2 r.central r.b.first
  inside : ∀ e∈p.2, r.central e.1=true ∧ r.central e.2=true

theorem trial (h : r.Long) {p : Trial V} (v : Accessible r p) :
    r.b.Complete (schedule r p) (r.s+r.h+toll r p+r.reserve) := by
  let path := p.2++p.2
  let pre := r.stages p.1
  let added := Island.extend r.b.axis r.b.marks pre path r.central
  have go := Orbit.rides_ok (l:=r.adjust p.1) (c:=r.b.axis) h.good.present
  have t : Found r.b.axis r.b.marks pre path r.central r.b.first := by
    intro x m
    obtain ⟨j,⟨a,y,k,f⟩,l⟩ := v.found x m
    exact ⟨j,⟨a,y,k,f.more (List.subset_append_left ..)⟩,l⟩
  have loc (e) (m : e ∈ path) := v.inside e ((List.mem_append.mp m).elim id id)
  have z : ConstantOn r.central path := fun e m => (loc e m).1.trans (loc e m).2.symm
  have even : Network.even path := fun x => by unfold path;rw [odd_join];simp
  have k : Paint.Loops r.b.axis r.b.marks added := t.closed h.good.axis z even go
  refine ⟨h.priorOK.extend k,?_,?_⟩
  · intro x
    by_cases u : r.central x=true
    · have p : r.b.Served added x := t.served h.good.axis z u
      exact p.right _
    · have p : r.b.Served r.prior x := h.early x (by grind)
      exact p.left _
  · intro i
    have s := bill_le r.b.d r.b.marks pre path r.central h.good.axis i
    have e : Island.part path r.central=path := List.filter_eq_self.mpr (fun e m => (loc e m).1)
    rw [e] at s
    have eq : sumOn path (fare r.b.d)=toll r p := by unfold path toll;rw [sum_append];grind
    rw [eq] at s
    have b : Paint.bill r.b.axis r.b.d added i≤Paint.bill r.b.axis r.b.d pre i+toll r p := by
      rw [show added=Paint.append pre (Island.lots r.b.axis r.b.marks pre path r.central) from rfl,
        Paint.append_bill]
      exact Rat.add_le_add_left.mpr s
    rw [schedule,Paint.append_bill]
    unfold toll at b ⊢
    exact Roll.clock_total (h.paid i) (h.ride v.phase i) Rat.le_refl b

theorem affordable (h : r.Long) (v : Useful r u) :
    Accessible r (reuse r u) ∧ toll r (reuse r u)≤penalty r.b u/gross r+2*r.b.price := by
  obtain ⟨t,y⟩ := pick_fee h v
  refine ⟨⟨t,tree_access h v t,?_⟩,?_⟩
  · intro e m
    rcases List.mem_append.mp m with l|l
    · obtain ⟨i,h,rfl⟩ := List.mem_map.mp l
      obtain ⟨a,c⟩ := List.mem_filter.mp h
      simp only [flag,decide_eq_true_eq] at c
      exact v.live i a c.1
    · exact v.links _ l
  · change 2*sumOn (branch r u (phaseAt r u)++r.b.tree) (fare r.b.d)≤_
    rw [sum_append];unfold cost at y
    unfold Town.price;grind

theorem best_of_two (h : r.Long) (v : Useful r u) (q : r.Compared g claim) :
    r.b.Complete (schedule r (elected r u)) (r.s+r.h+toll r (elected r u)+r.reserve) ∧
    toll r (elected r u)≤(1-r.s)*(1-r.s)/r.h ∧
    toll r (elected r u)≤penalty r.b u/gross r+2*r.b.price := by
  have t := h.returned q
  have k : Accessible r r.select := ⟨t.1,t.2.2.1,t.2.2.2⟩
  have a : toll r r.select ≤ (1-r.s)*(1-r.s)/r.h := by
    rw [←h.limit_eq]
    exact Rat.mul_le_mul_of_nonneg_left t.2.1 (by decide)
  obtain ⟨m,b⟩ := affordable h v
  unfold elected;split
  · next p => exact ⟨trial h k,a,Rat.le_trans p b⟩
  · next p => exact ⟨trial h m,Rat.le_trans (by grind) a,b⟩
end Offline2087.Follow
