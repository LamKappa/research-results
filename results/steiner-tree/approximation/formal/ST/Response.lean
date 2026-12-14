import ST.Stop
/-! A response chosen on actual terminal labels can be interpreted on
the original abstract ports. The assignment need not be injective. -/
namespace ST
open KSum Deal
variable {Q V : Type} [DecidableEq Q] {x : Item Q}
    {y : LiveSet Q Q} {F X : Finset Q} {o : Q → Outcome}

def Item.update (x : Item Q) (F : Finset Q) (y : LiveSet Q Q) : Item Q :=
  {x with current := y, group := x.group.next (x.current.used \ F)}

theorem Reply.port (ok : x.OK) (p : Reply x.current y F x.group o) :
    internal y.net y.used x.ports := by
  intro i hi
  have t := p.subset_old ok.valid hi
  by_cases n : ∃ k ∈ x.group.live, i ∈ (x.group.spec k).keys
  · obtain ⟨k,hk,h⟩ := n
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    rw [(p.here k hk).ends]
    have a := ok.internal _ (ok.valid.mode k hk).a
    have old := ok.internal _ t
    unfold Mode.rewire
    split
    · exact ⟨(ok.internal _ (ok.valid.mode k hk).b).1,a.2⟩
    · exact a
    · exact ⟨a.1,old.2⟩
    exact old
  push Not at n
  rw [(p.there _ n).2]
  exact ok.internal _ t

theorem Reply.ok (ok : x.OK) (p : Reply x.current y F x.group o) :
    (x.update F y).OK :=
  ⟨ok.limited,p.next ok.valid,Reply.port (x:=x) ok p,ok.paths⟩

theorem Reply.untouched_all (p : Reply x.current y x.current.used x.group o) :
    x.update x.current.used y = x := by
  have same (i) : (i ∈ y.used ↔ i∈x.current.used) ∧ y.net.ends i = x.current.net.ends i := by
    by_cases h : ∃ k ∈ x.group.live, i ∈ (x.group.spec k).keys
    · obtain ⟨k,hk,a⟩ := h
      have t := p.here k hk
      have e := t.no_change (by simp [Mode.stays])
      rw [e] at t
      exact t.plain a
    push Not at h
    exact p.there _ h
  have u : y.used=x.current.used := Finset.ext fun i => (same i).1
  have v : y.net.ends=x.current.net.ends := funext fun i => (same i).2
  have e : y=x.current := by
    obtain ⟨a,b,c,⟨f,⟨w⟩⟩,m⟩ := x
    obtain ⟨r,⟨s⟩⟩ := y
    simp_all only
  rw [e,Item.update,Finset.sdiff_self]
  simp [Family.next]

def Translated (x : Item Q) (f : Q → V) (F X : Finset Q) (o : Q → Outcome)
    (H : Q → V × V) :=
  (∀ k∈x.group.live,
    let m := x.group.spec k
    Allowed (m.flags (x.current.used \ F)) (o k) ∧ (NeedsE (o k) → m.id .e ∈ x.current.used) ∧
    (∀ t, m.id t ∈ X ↔ keepRole (o k) t (m.id t ∈ F)) ∧
    (∀ t, H (m.id t) = Problem.embed f (m.rewire x.current (o k) t))) ∧
  (∀ i, (∀ k∈x.group.live, i∉(x.group.spec k).keys) →
    (i∈X ↔ i∈F) ∧ H i = Problem.link x f i)

theorem Translated.native {f : Q → V} {H : Q → V × V} (ok : x.OK)
    (sub : F ⊆ x.current.used) (t : Translated x f F X o H) :
    ∃ y, Reply x.current y F x.group o ∧ y.used=X ∧
      ∀ i, Problem.embed f (y.net.ends i) = H i := by
  let U := x.group.live ×ˢ roles
  let idx := fun z : Q × Role => (x.group.spec z.1).id z.2
  let target := fun z : Q × Role => (x.group.spec z.1).rewire x.current (o z.1) z.2
  have inj (a) (ha : a∈U) (b) (hb : b∈U) (e : idx a=idx b) : a=b := by
    obtain ⟨a,r⟩ := a
    obtain ⟨b,s⟩ := b
    have h := (Finset.mem_product.mp ha).1
    have k := (Finset.mem_product.mp hb).1
    by_cases v : a=b
    · subst b
      exact Prod.ext rfl ((ok.valid.mode _ h).unique e)
    exact (Finset.disjoint_left.mp (ok.valid.separate _ h _ k v)
      ((x.group.spec a).key r) (by change idx (a,r) ∈ _
                                   rw [e];exact (x.group.spec b).key s)).elim
  obtain ⟨B,h,q⟩ := scatter U idx target x.current.net.ends inj
  have unchanged (i) (v : ∀ k∈x.group.live, i∉(x.group.spec k).keys) :
      B i=x.current.net.ends i := by
    refine q i fun z hz e => v _ (Finset.mem_product.mp hz).1 ?_
    rw [e];exact (x.group.spec z.1).key z.2
  have update (k) (hk : k∈x.group.live) (r) :
      B ((x.group.spec k).id r) = (x.group.spec k).rewire x.current (o k) r :=
    h (k,r) (Finset.mem_product.mpr ⟨hk,all_roles _⟩)
  refine ⟨⟨X,⟨B⟩⟩,⟨sub,?_,?_⟩,rfl,?_⟩
  · intro k hk
    obtain ⟨a,b,c,_⟩ := t.1 k hk
    exact ⟨a,b,c,update k hk⟩
  · exact fun i a => ⟨(t.2 i a).1,unchanged i a⟩
  intro i
  change Problem.embed _ (B i) = _
  by_cases m : ∃ k ∈ x.group.live, i ∈ (x.group.spec k).keys
  · obtain ⟨k,hk,hi⟩ := m
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hi
    rw [update k hk]
    exact ((t.1 k hk).2.2.2 r).symm
  push Not at m
  rw [unchanged i m];exact (t.2 i m).2.symm

end ST
