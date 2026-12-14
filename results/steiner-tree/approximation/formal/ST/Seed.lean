import ST.Located
/-! An item can be enumerated once over a fixed port alphabet. Its
current link table may be an arbitrarily late state of a purchase. -/
namespace ST
open KSum Physical
structure Item (V : Type) where
  sheet : Sheet V V
  physical : Network V V
  ports : Finset V
  current : LiveSet V V
  group : Family V V V

structure Item.OK {V : Type} [DecidableEq V] (t : Item V) : Prop where
  limited : Limited t.group
  valid : Valid t.sheet t.current t.group
  internal : ST.internal t.current.net t.current.used t.ports
  paths : Covers t.sheet t.physical t.ports

namespace Branch
variable {V : Type} [DecidableEq V] {w : World V} {u : V} {t : Branch V}
    {A : Finset V} {bend : Option V} {c : V → V → ℝ}

theorem Entry.collect (e : Entry w t u bend A) (pr : t.Prices c)
    (atTop : ∀ i j, t.label=.discount i j →
      A={u} ∧ (w.map u).pair.2=t.anchor) :
    Collect w (price w.map c) (Located t u) t.Fund := by
  induction t generalizing u bend A with
  | leaf => exact Collect.empty .. 
  | node v m l a r b il ir =>
    have L := il e.left pr.2.2.1 (fun i j h => (e.legal.2.2.1 i j h).elim)
    have R := ir e.right pr.2.2.2 (fun _ _ _ => ⟨rfl,by rw [e.built.pair]⟩)
    let Both := fun x => Located l v x ∨ Located r v x
    have pool : Collect w (price w.map c) Both (l.Fund+r.Fund) :=
      L.add R (fun _ a _ b => Located.siblings e.fresh e.legal.2.2.1 a b)
        (fun _ h => .inl h) (fun _ h => .inr h)
    have lift : ∀ x, Both x → Located (node v m l a r b) u x :=
      fun _ h => h.elim (fun z => z.left e.fresh _) (fun z => z.right e.fresh _)
    rw [Fund]
    cases m with
    | ordinary | star =>
      simp [Mark.gift]
      exact pool.mono lift
    | discount i j =>
      obtain ⟨rfl,h⟩ := atTop i j rfl
      have nb : bend=none := by
        cases bend with
        | none => rfl
        | some x => exact (by have nope := (e.ok _ rfl).1.1; contradiction)
      subst bend
      have site : Site w v u l a r b i j := ⟨e,h⟩
      have one : Collect w (price w.map c) (fun t => t=install v u l a r b i j)
          ((fan l a r b).discount i j) :=
        Collect.single site.valid (install_small site.top.2.2.2.1 site.top.2.2.2.2) rfl
          (site.priced pr)
      rw [Mark.gift]
      apply pool.add one _ lift
      · rintro _ rfl
        exact install_loc
      rintro x x0 _ rfl
      exact (x0.elim (fun h => site.apart_left h) (fun h => site.apart_right h)).flip

theorem realize (fresh : t.Fresh) (leg : t.Legal) (safe : t.Safe) (pr : t.Prices c) :
    ∃ (D : MapOn V) (m : Family V V V),
      Built D t t.root none ∧
      Item.OK ⟨sheet D t,treeMap D,t.leaves,startSet D t,m⟩ ∧
      spans (wire D) t.forks t.leaves ∧
      t.forks.card+1=t.leaves.card ∧
      potential (sheet D t) (startSet D t) m (price D c) = t.score 0 := by
  obtain ⟨D,h⟩ := fresh.build t.root none
  have e := Entry.initial fresh leg h
  obtain ⟨m,b,v,_,f⟩ := e.collect pr (fun i j a => (safe i j a).elim)
  refine ⟨D,m,h,⟨b,v,h.normal,h.covers fresh⟩,h.spans,fresh.size,?_⟩
  have eq : gross (sheet D t) (startSet D t) (price D c) = t.score 0 + t.Fund :=
    e.cost (by simp) pr
  change (∑ k ∈ m.live, (m.spec k).cutback (sheet D t) (startSet D t) (price D c)) =
    t.Fund at f
  rw [potential,eq,f,add_sub_cancel_right]

theorem seed (fresh : t.Fresh) (pr : t.Prices c) (p : t.Pos) :
    ∃ (x : Item V), x.OK ∧ x.ports=t.leaves ∧
      spans x.current.net x.current.used x.ports ∧
      x.current.used.card+1=x.ports.card ∧
      potential x.sheet x.current x.group (fun i => c (x.physical.ends i).1 (x.physical.ends i).2)
        ≤ baseRate*t.cost ∧
      ∃ v D, t.Similar v ∧ Built D v v.root none ∧
        x.physical=treeMap D ∧ x.sheet=sheet D v := by
  obtain ⟨s,k,g,z,h⟩ := initial p
  obtain ⟨D,m,d,ok,sp,n,eq⟩ := realize (k.fresh fresh) g z (k.prices pr)
  exact ⟨_,ok,k.leaves_eq.symm,sp,n,eq.le.trans h,s,D,k,d,rfl,rfl⟩
end Branch
end ST
