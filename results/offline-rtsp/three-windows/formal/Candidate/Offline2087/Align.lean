import Candidate.Offline2087.Exchange
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} [DecidableEq V] {b : Scene V} {β : Rat}
    {s t z w : State V} {m n : Move V} {i j : Nat} {e : Edge V}

def preserves (s t : State V) := ∀ e ∈ t.bought, ¬openEdge s.groups e

omit [DecidableEq V] in
theorem quiet (h : preserves s t) {C : Side V} (k : C ∈ s.groups) : ConstantOn C t.bought := by
  intro e m
  have a : crosses C e ≠ true := fun p => h e m ⟨C,k,p⟩
  unfold crosses at a;grind

omit [DecidableEq V] in
theorem joint_block (r : Node b β s) (v : Node b β t)
    (con : ∀ D ∈ t.groups, ConstantOn D s.bought)
    {C : Side V} (k : C ∈ s.groups) (m : ConstantOn C t.bought) : C ∈ t.groups := by
  obtain ⟨x,h⟩ := r.ok.parts.parts.nonempty _ k
  obtain ⟨D,d,a⟩ := v.ok.parts.parts.find x
  have eq : C=D := by
    funext y
    have l := r.ok.parts.paths C k D (con _ d) x y h
    have z := v.ok.parts.paths D d C m x y a
    exact Bool.eq_iff_iff.mpr ⟨fun p => (l p).symm.trans a,fun p => (z p).symm.trans h⟩
  rw [eq];exact d

omit [DecidableEq V] in
theorem off_common (same : (m.active s).Perm (n.active t)) {C : Side V}
    (left : C ∈ m.off s) (right : C ∈ t.groups) : C ∈ n.off t := by
  apply List.mem_filter.mpr
  by_cases p : n.burn C=true
  · have u := same.mem_iff.mpr (List.mem_filter.mpr ⟨right,p⟩)
    have a := (List.mem_filter.mp left).2
    have c := (List.mem_filter.mp u).2
    grind
  · exact ⟨right,by grind⟩

omit [DecidableEq V] in
theorem two_exceptions (r : Node b β s) (e : Edge V) (m : Move V) :
    (meeting (m.off s) e).length ≤ 2 := by
  have k : (meeting (m.off s) e).Sublist (meeting s.groups e) :=
    (show (m.off s).Sublist s.groups from List.filter_sublist).filter _
  have u := r.ok.parts.parts
  have t := sumOn_constant (meeting s.groups e) 1
  rw [Rat.mul_one] at t
  have f : speed s.groups e=((meeting s.groups e).length:Rat) := by
    rw [←t,meeting,Join.sum_mask];rfl
  have rate : speed s.groups e ≤ 2 := by
    by_cases p : 0 < speed s.groups e
    · have l := one_or_two u (List.Sublist.refl _) p;grind
    · grind
  rw [f] at rate
  exact Nat.le_trans k.length_le (Rat.natCast_le_natCast.mp (by rw [Rat.natCast_ofNat];exact rate))

def Reconciled (o : V) (vs : List V) (z w : State V) (active : Parts V) :=
  w.bought.Perm z.bought ∧ ∃ P U : Parts V, P ⊆ z.asleep ∧ P ⊆ w.asleep ∧
    U.length≤2 ∧ (∀ C ∈ U, C o=false) ∧ Snapshot vs z.bought (active++P) U

theorem split_form (ready : b.Ready) (h : Linked (b.atPrice β) s t)
    (r : Node b β s) (u : Node b β t) (a : Tick b β s m) (p : 0 < m.dt)
    (e' : e ∈ t.bought) (cross : openEdge s.groups e)
    (l : Chain b β z i (m.apply s)) (k : Chain b β w j (n.apply t))
    (eq : Sync b.vs z w) (same : (m.active s).Perm (n.active t)) :
    Reconciled b.root b.vs z w (m.active s) := by
  have trees := same_trees ready h r u a p e' cross l k eq
  obtain ⟨sub,d⟩ := no_dispute h r u a p e' cross
  let U := meeting (m.off s) e
  let P := others (m.off s) e
  have included : P ⊆ m.off s := fun _ h => (List.mem_filter.mp h).1
  refine ⟨trees,P,U,fun _ j => l.sleeping (included j),?_,two_exceptions r e m,?_,?_⟩
  · intro C y
    have c := included y
    have hit := (List.mem_filter.mp y).2
    have q := (List.mem_filter.mp c).1
    apply k.sleeping
    apply off_common same c
    refine joint_block r u (fun D h f x => u.ok.parts.confined _ h f (sub x)) q ?_
    intro f hf
    by_cases y : f ∈ s.bought
    · exact r.ok.parts.confined C q f y
    · have missing : Missing (b.atPrice β) s f := ⟨u.cost_eq h.aligned.symm hf,y⟩
      have ef := Node.unique ready r d missing
      change (!(crosses C e))=true at hit
      unfold crosses at hit;rw [←ef];grind
  · intro C m₀
    exact (a.legal.sleep C (List.mem_filter.mp m₀).1).1
  · have v : (m.active s++P++U).Perm s.groups := by
      rw [List.append_assoc]
      have g : (U++P).Perm (m.off s) := List.filter_append_perm ..
      have b : (P++U).Perm (m.off s) := List.perm_append_comm.trans g
      exact (List.Perm.append_left _ b).trans (List.filter_append_perm ..)
    exact ⟨(r.ok.parts.parts.perm v.symm).count b.vs,fun C q => l.rank r C (v.mem_iff.mp q)⟩

omit [DecidableEq V] in
theorem Reconciled.reverse {A B : Parts V} {o : V} {vs : List V} (t : Reconciled o vs z w A)
    (p : A.Perm B) : Reconciled o vs w z B := by
  obtain ⟨eq,X,Y,l,r,n,h,k⟩ := t
  refine ⟨eq.symm,X,Y,r,l,n,h,?_,?_⟩
  · intro v m
    have e := k.partitioned v m
    rw [sum_perm ((p.append_right X).append_right Y)] at e
    exact e
  · intro C m
    have t := k.solid C (((p.append_right X).append_right Y).mem_iff.mpr m)
    unfold PackedRank internal at *
    rw [sum_perm eq]
    exact t

theorem aligned_layer (ready : b.Ready) (positive : 0≤β)
    (h : Linked (b.atPrice β) s t) (r : Node b β s) (u : Node b β t)
    (a : Tick b β s m) (p : 0<m.dt) (d : Tick b β t n) (q : 0<n.dt)
    (l : Chain b β z i (m.apply s)) (k : Chain b β w j (n.apply t))
    (eq : Sync b.vs z w) : SplitLayer (o:=b.root) b.vs z.read w.read (m.piece s) := by
  have v := l.snap r
  have same := active_pair (ready.data positive) h.aligned r.ok u.ok a.legal p d.legal q
  refine ⟨⟨_,l.sleeping,v⟩,?_⟩
  by_cases e : ∃ x ∈ t.bought, openEdge s.groups x
  · obtain ⟨x,e,g⟩ := e
    exact .inr (split_form ready h r u a p e g l k eq same)
  by_cases f : ∃ x ∈ s.bought, openEdge t.groups x
  · obtain ⟨x,f,g⟩ := f
    exact .inr ((split_form ready h.reverse u r d q f g k l eq.symm same.symm).reverse same.symm)
  · refine .inl ⟨full_exchange ready l.endNode.1 k.endNode.1 eq,m.off s,l.sleeping,?_,v⟩
    intro C x
    have z₁ : preserves s t := fun p q r => e ⟨p,q,r⟩
    have z₂ : preserves t s := fun p q r => f ⟨p,q,r⟩
    have y : C ∈ s.groups := (List.mem_filter.mp x).1
    exact k.sleeping (off_common same x (joint_block r u (fun _ m => quiet z₂ m) y (quiet z₁ y)))

end Offline2087.Growth
