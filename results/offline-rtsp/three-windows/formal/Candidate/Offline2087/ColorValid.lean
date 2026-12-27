import Candidate.Offline2087.ColorLP

namespace Offline2087.Color.System
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope
variable {C V : Type} [DecidableEq C] [DecidableEq V] (s : System C V)
    (z : Vec (Key C V))

omit [DecidableEq C] [DecidableEq V] in
theorem unit_cost (i : C) :
    LP.act (s.charge i).1 z=pay s.edges ((fromPoint z).X i) s.cost := by
  change sumOn (s.edges.map _) _=_
  rw [sum_map];apply sumOn_congr;intro e _
  exact Rat.mul_comm ..

omit [DecidableEq C] in
theorem unit_sum (v : V) (t : Rat) :
    LP.act (s.supply v t).1 z=t*sumOn s.labels (fun i => (fromPoint z).Y i v) := by
  change sumOn (s.labels.map _) _=_
  rw [sum_map];exact sum_left ..

omit [DecidableEq C] [DecidableEq V] in
theorem bound_charge (i : C) (v : V) : LP.act (s.allow i v).1 z=(fromPoint z).Y i v := by
  change (1:Rat)*z (yKey i v)+0=_
  rw [Rat.one_mul,Rat.add_zero];rfl

omit [DecidableEq C] in
theorem accounting :
    LP.holds s.rows z ↔
      (∀ i ∈ s.labels, pay s.edges ((fromPoint z).X i) s.cost ≤ s.budget i) ∧
      (∀ v ∈ s.vs, sumOn s.labels (fun i => (fromPoint z).Y i v)=s.want v ∧
        ∀ i ∈ s.labels, (fromPoint z).Y i v≤s.bound i v) := by
  simp only [LP.holds,rows,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    List.forall_mem_cons,unit_cost,unit_sum,bound_charge]
  apply and_congr Iff.rfl
  apply forall_congr';intro v
  apply forall_congr';intro _
  change (1*sumOn s.labels (fun i => (fromPoint z).Y i v)≤1*s.want v ∧
    (-1)*sumOn s.labels (fun i => (fromPoint z).Y i v)≤(-1)*s.want v ∧
    (∀ i ∈ s.labels, (fromPoint z).Y i v≤s.bound i v)) ↔ _
  grind

def lifted (S : V → Bool) := fun v => S (s.rep v)

theorem incidence (i : C) (v : V) (S : V → Bool) (j : C) :
    Join.bill (s.keysAt j) (Join.cross (s.query i v).network S) z =
      if i=j then boundary s.edges (fun e => z (xKey i e)) (s.lifted S) else 0 := by
  have y (u : V) : Join.chooseOn (Join.cross (s.query i v).network S) z (yKey j u)=0 := by
    simp only [Join.chooseOn,Join.cross,LP.Demand.network,query,link,yKey]
    split <;> simp
  rw [Join.bill,keysAt,sum_append,sum_map,sumOn_congr _ (fun u _ => y u),all_zero,
    Rat.zero_add,sum_map]
  by_cases t : i=j
  · subst j;rw [ite_eq_left rfl]
    apply sumOn_congr;intro e _
    simp only [Join.chooseOn,Join.cross,LP.Demand.network,query,link,xKey,ite_true,
      lifted,edgeCut]
    grind
  · rw [ite_eq_right t]
    apply Eq.trans _ (all_zero s.edges);apply sumOn_congr;intro e _
    simp [Join.chooseOn,Join.cross,LP.Demand.network,query,link,xKey,Ne.symm t]

variable {s}
theorem cuts_eq (h : s.Data) (i : C) (v : V) (S : V → Bool) :
    (s.query i v).cut s.keys z S=boundary s.edges ((fromPoint z).X i) (s.lifted S) := by
  unfold LP.Demand.cut Cut.cost Join.bill keys
  rw [sum_flat]
  let u := boundary s.edges (fun e => z (xKey i e)) (s.lifted S)
  change sumOn s.labels _=u
  exact (sumOn_congr _ (g:=fun j => if i=j then u else 0)
    (fun j _ => incidence s z i v S j)).trans (Payment.sum_one h.labels_clean (h.labels_full i)
      (fun _ => u))

theorem demands (h : s.Data) :
    (∀ t ∈ s.cuts, LP.Demand.validAt t s.keys z) ↔
    (∀ i (S : V → Bool), (∀ x ∈ s.ports, S x=false) → ∀ v, S v=true →
      2*(fromPoint z).Y i v ≤ boundary s.edges ((fromPoint z).X i) S) := by
  constructor
  · intro p i S away v hit
    have free : v ∉ s.ports := fun t => by have := away v t;grind
    have u : s.query i v ∈ s.cuts := List.mem_flatMap.mpr
      ⟨i,h.labels_full i,List.mem_map.mpr
        ⟨v,List.mem_filter.mpr ⟨h.vs_full _,decide_eq_true free⟩,rfl⟩⟩
    have k := p _ u S ⟨hit,away _ h.root_mem⟩
    have e : s.lifted S=S := by
      funext x;rw [lifted,rep];split
      · next w => rw [away _ h.root_mem,away _ w]
      · rfl
    rw [cuts_eq z h,e] at k;exact k
  · intro p t m
    obtain ⟨i,_,inRow⟩ := List.mem_flatMap.mp m
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp inRow
    have free : v ∉ s.ports := of_decide_eq_true (List.mem_filter.mp k).2
    intro S sep
    rw [cuts_eq z h]
    apply p i _ _ v
    · rw [lifted,rep,ite_eq_right free];exact sep.1
    · intro u m;rw [lifted,rep,ite_eq_left m];exact sep.2

theorem equivalent (h : s.Data) :
    LP.fitting s.keys s.rows s.cuts 2 z ↔ s.Valid (fromPoint z) := by
  rw [LP.fitting,LP.ok,accounting,demands z h]
  constructor
  · rintro ⟨⟨b,k,u⟩,y⟩
    refine ⟨fun i v => ⟨(b _ (h.full (yKey i v))).1,
      (u v (h.vs_full _)).2 i (h.labels_full _)⟩,
      fun v => (u v (h.vs_full _)).1,?_,fun i => k i (h.labels_full _),y⟩
    intro i e
    have t := b _ (h.full (xKey i e))
    rw [Rat.natCast_ofNat] at t;exact t
  · intro v
    refine ⟨⟨?_,fun i _ => v.price i,fun u _ =>
      ⟨v.complete u,fun i _ => (v.resp i u).2⟩⟩,v.rooted⟩
    rintro ⟨i,x,r⟩ _
    rw [Rat.natCast_ofNat]
    cases r with
    | none =>
      obtain ⟨p,q⟩ := v.resp i x
      change 0 ≤ (fromPoint z).Y i x ∧ (fromPoint z).Y i x ≤ 2
      unfold bound at q;grind
    | some y => exact v.capacity i (x,y)

theorem solve_spec (h : s.Data) :
    match s.solve with
    | none => ¬∃ q, s.Valid q
    | some q => s.Valid q := by
  have r := h.model.solve s.rows (yKey s.seed s.root) 2
  unfold solve answer
  cases e : LP.solveCuts s.vs s.keys s.rows s.cuts (yKey s.seed s.root) 2 with
  | none =>
    rw [e] at r
    rintro ⟨q,p⟩;apply r
    exact ⟨point q,(equivalent _ h).mpr (by rw [point_val];exact p)⟩
  | some t =>
    rw [e] at r
    exact (equivalent _ h).mp r
end Offline2087.Color.System
