import Candidate.Numbered
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}


def Equivalent (d : Space V) (se : List (Ball V)) (s t : Stage V) :=
  s.rep=t.rep ∧ house d se s=house d se t

theorem in_span (e : Basis pool se) (full : ∀ v, v ∈ pool)
    (sep : Separate d se s) (δ0 : 0 ≤ δ) (δ1 : δ < delay d pool se s endTime) :
    Separate d se (inflate se s δ) ∧ Equivalent d se s (inflate se s δ) := by
  have ok : Separate d se (inflate se s δ) := by
    intro i a j b neq
    change s.rep i≠s.rep j at neq
    have f := delay_ltPair d pool se s endTime (p:=(i,j)) (cart_mem.mpr ⟨a,b⟩)
    rw [delayPair,ite_eq_right neq] at f
    have q : δ < (d.d i.1 j.1 - s.rad i - s.rad j)/(speed se s i+speed se s j) := by
      dsimp only at f;grind
    have p : 0 < speed se s i+speed se s j :=
      by have := e.speed_pos s a;have := e.speed_pos s b;grind
    have cost := (Rat.mul_lt_mul_right p).mpr q
    rw [Rat.div_mul_cancel (Rat.ne_of_gt p)] at cost
    simp only [inflate];grind
  refine ⟨ok,rfl,?_⟩
  funext x
  cases old : house d se s x with
  | some u =>
    obtain ⟨i,a,h,rfl⟩ := housed old
    exact (ok.owns a (Rat.le_trans h ((inflate_after se s δ0).rad e a))).symm
  | none =>
    cases z : house d se (inflate se s δ) x with
    | none => rfl
    | some u =>
      obtain ⟨i,m,v,_⟩ := housed z
      have off : s.rad i<d.d i.1 x := by
        apply Rat.not_le.mp
        intro p;rw [sep.owns m p] at old;contradiction
      have l := extend_to_edge e d m (full x) off endTime
      have r := (Rat.mul_lt_mul_right (e.speed_pos s m)).mpr δ1
      simp only [inflate] at v;grind

theorem Equivalent.related (eq : Equivalent d se s t) : sameCell d se s=sameCell d se t := by
  funext x y;rw [sameCell,sameCell,eq.2]

theorem Equivalent.group (eq : Equivalent d se s t) (pool : List V) :
    cell d pool se s=cell d pool se t := by
  funext a;rw [cell,cell,eq.2]

theorem Equivalent.bill (eq : Equivalent d se s t) (pool : List V) :
    charge d pool se s=charge d pool se t := by
  funext x y;rw [charge,charge,eq.related,eq.2,eq.group]

theorem Equivalent.joint (h : Equivalent d se s t) (a : Separate d se s) (b : Separate d se t) :
    Geo.joint d se s=Geo.joint d se t := by
  funext x y;rw [a.joint,b.joint,h.related]

theorem Equivalent.site (h : Equivalent d se s t) (o : V) :
    center d se s o=center d se t o := by funext x;rw [center,center,h.2]
theorem Equivalent.proj (h : Equivalent d se s t) (o : V) :
    project d se s o=project d se t o := by funext x;rw [project,project,h.2,h.site]

theorem Equivalent.items (h : Equivalent d se s t) :
    labelList se s=labelList se t := by
  unfold labelList active
  rw [h.1]

theorem output_same {s' t' : Stage V} (h : Equivalent d se s s') (g : Equivalent d se t t')
    (pool : List V) (o : V) :
    description d pool se s t o=description d pool se s' t' o := by
  unfold description group
  simp only [g.items,contacts,backbone,g.group,g.site,g.proj,h.proj]

theorem same_fee {s' t' : Stage V} (h : Equivalent d se s s') (g : Equivalent d se t t')
    (a : Separate d se s) (b : Separate d se t) (a' : Separate d se s') (b' : Separate d se t')
    (pool : List V) (l : Graph V) :
    fee d pool se l (s,t)=fee d pool se l (s',t') := by
  simp only [fee,charges,interior,g.joint b b',h.joint a a',g.bill,h.bill]

theorem midpoint (e : Basis pool se) (full : ∀ v, v ∈ pool)
    (v : Valid d se s) (finish : s.time ≤ endTime) (m : t ∈ samples d pool se s endTime) :
    let u := inflate se t (delay d pool se t endTime/2)
    t.time<u.time ∧ u.time<(tick d pool se t endTime).time ∧
    Separate d se u ∧ Equivalent d se t u := by
  obtain ⟨z,sep,_,_,before⟩ := sample_spec e v finish m
  have pos := (chosen_iff.mp m).2
  have le := Rat.le_of_lt before
  have eq := (tick_facts e z le).2.2.1
  refine ⟨?_,?_,in_span (endTime:=endTime) e full sep (by grind) (by grind)⟩ <;> simp only [inflate] <;> grind

end OnlineRTSP.Geo
