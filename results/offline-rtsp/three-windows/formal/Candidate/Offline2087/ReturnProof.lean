import Candidate.Offline2087.ReturnPlan
namespace Offline2087.Recovery
open OnlineRTSP OnlineRTSP.Network Offer Color Channel Island Quota

variable {C V : Type} [DecidableEq C] [DecidableEq V]
    {r : Recovery C V} {i j : C} {q : Color.Fraction C V} {T : Rat} {B : Nat}
    {x y : V} {g : Graph V}

theorem usable_iff (r : Recovery C V) (i : C) (v : V) :
    r.usable i v=true ↔
      ∃ j ∈ r.axis.labels, r.axis.live j=true ∧ r.axis.rank i≤r.axis.rank j ∧
        r.project v ∈ r.offered j := by
  simp only [usable,List.any_eq_true,Bool.and_eq_true,Axis.before,decide_eq_true_eq,and_assoc]

omit [DecidableEq V] in
theorem Valid.anchor (h : r.Valid) :
    r.axis.live r.axis.late=true ∧ r.home ∈ r.offered r.axis.late ∧ r.project r.home=r.home :=
  ⟨(h.time.clock (x:=1) (by decide)).1,List.mem_append_left _ h.late,ite_eq_left h.center⟩

theorem Valid.ready (h : r.Valid) (a : r.axis.live i=true) (u : r.project x=r.home) :
    r.usable i x=true :=
  (usable_iff ..).mpr ⟨r.axis.late,h.time.full _,h.anchor.1,h.time.latest a,
    u.symm ▸ h.anchor.2.1⟩

theorem Valid.price (h : r.Valid) (k : r.sys.Directed r.fee T B q) :
    (r.net q).best r.cost ∈ (r.net q).direct (r.net q).slots ∧
    sumOn (r.solution q) (fare r.d)≤T := by
  obtain ⟨u,v⟩ := (h.balanced k).best (cost:=r.cost) (fun _ => r.d.pos ..)
  rw [h.quote] at v
  rw [solution,sum_map]
  exact ⟨u,Rat.le_trans v k.paid⟩

/-- Every actual father step enters a vertex that was unavailable at the
time the step was added. In particular an artificial return never occurs. -/
theorem Valid.physical (h : r.Valid) (k : r.sys.Directed r.fee T B q)
    {e : ArcId V} (m : e ∈ ((r.net q).best r.cost).1) :
    r.usable (r.origin e.1) (orient e).2=false ∧
      r.fee (r.origin e.1) (orient e)=r.cost (orient e) := by
  have d := h.balanced k
  have p := (d.loop (pre:=[]) (l:=(r.net q).slots) rfl).rows _ (h.price k).1
  have v : r.usable (r.origin e.1) (orient e).2=false := (p.1.details m).2.2.1
  exact ⟨v,by rw [fee,v];rfl⟩

theorem Valid.found (h : r.Valid) (k : r.sys.Directed r.fee T B q) :
    Found r.axis r.marks r.prior (r.solution q) r.central r.first := by
  intro v flag
  let Q := fun x => ∃ j, Has r.axis r.marks r.prior (r.solution q) (r.project x) j ∧
    r.axis.rank (r.first v)≤r.axis.rank j
  have p : Q v := by
    apply (h.balanced k).reached (h.price k).1 v Q
    · intro x e
      rcases e with m|⟨u,m,p,t⟩
      · have y : x=r.home := List.mem_singleton.mp m
        rw [y]
        exact ⟨r.axis.late,⟨h.anchor.1,_,h.anchor.2.1,by rw [h.anchor.2.2];exact Linked.refl _ _⟩,
          h.time.latest (h.live v)⟩
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
        change r.usable (r.origin (r.stage i)) x=true at t
        rw [h.origin,usable_iff] at t
        obtain ⟨j,_,a,b,l⟩ := t
        exact ⟨j,⟨a,_,l,Linked.refl _ _⟩,Nat.le_trans p b⟩
    · intro e m _ prev
      obtain ⟨i,⟨u,y,f,t⟩,z⟩ := prev
      have a : r.arc (orient e) ∈ r.solution q := List.mem_map.mpr ⟨_,m,rfl⟩
      exact ⟨i,⟨u,y,f,(joined a).symm.trans t⟩,z⟩
  unfold Q at p
  rw [project,ite_eq_left flag] at p;exact p

omit [DecidableEq C] [DecidableEq V] in
theorem projected (h : r.central r.home=true) (x : V) :
    r.central (r.project x)=true := by unfold project;split <;> assumption

def Good (r : Recovery C V) (T : Rat) (g : Graph V) :=
  sumOn g (fare r.d)≤T ∧ Found r.axis r.marks r.prior g r.central r.first ∧
    ∀ e ∈ g, r.central e.1=true ∧ r.central e.2=true

theorem Valid.result (h : r.Valid) (k : r.sys.Directed r.fee T B q) :
    r.Good T (r.solution q) := by
  refine ⟨(h.price k).2,h.found k,?_⟩
  intro e m;obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact ⟨projected h.center _,projected h.center _⟩

theorem Valid.solve (h : r.Valid) (bp : 0<B) :
    match r.solve T B with
    | none => ¬∃ q, r.sys.Directed r.fee T B q
    | some g => r.Good T g := by
  have a := Color.System.route_spec r.fee h.input bp T
  unfold Recovery.solve
  cases p : r.sys.route r.fee T B with
  | none => rw [p] at a;exact a
  | some u => rw [p] at a;exact h.result a

theorem Valid.complete (h : r.Valid) (bp : 0<B) (feasible : ∃ q, r.sys.Directed r.fee T B q) :
    ∃ g, r.solve T B=some g ∧ r.Good T g := by
  have a := h.solve (T:=T) bp
  cases e : r.solve T B with
  | none => rw [e] at a;exact False.elim (a feasible)
  | some g => rw [e] at a;exact ⟨g,rfl,a⟩

end Offline2087.Recovery
