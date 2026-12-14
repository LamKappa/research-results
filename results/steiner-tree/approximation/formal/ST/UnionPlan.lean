import ST.Fibers
namespace ST.Rack
open KSum Physical Deal
variable {A Q V : Type} [DecidableEq A] [DecidableEq Q] [DecidableEq V] [Fintype A]
    {r : Rack A Q V} {F : A → Finset Q} {a : A} {i : Q}

theorem shape (h : ∀ a, (r.item a).OK) (a : A) (k : Q)
    (hk : k∈(r.item a).group.live) :
    Mode.Shape r.live (r.group.spec (a,k)) := by
  let x := r.item a
  let m := x.group.spec k
  have s : Mode.Shape x.current m := ((h a).valid.mode k hk).toShape
  refine ⟨(own_inj a).comp s.unique,live_mem.mpr s.a,live_mem.mpr s.b,live_mem.mpr s.c,?_,?_,?_⟩
  · exact congrArg (r.pos a) s.by_
  · exact congrArg (r.pos a) s.cy
  exact fun z => congrArg (r.pos a) (s.ez (live_mem.mp z))

theorem apart_mode (h : ∀ a, (r.item a).OK)
    (k : A×Q) (hk : k ∈ r.group.live) (j : A×Q) (hj : j ∈ r.group.live) (ne : k≠j) :
    Disjoint (r.group.spec k).keys (r.group.spec j).keys := by
  obtain ⟨a,u⟩ := k
  obtain ⟨b,v⟩ := j
  apply Finset.disjoint_left.mpr
  intro i hi h'
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,_,eq⟩ := Finset.mem_image.mp h'
  have e : b=a := congrArg Prod.fst (Sum.inl.inj eq)
  subst b
  have k : u≠v := fun t => ne (by rw [t])
  have d := (h a).valid.separate u (group_mem.mp hk) v (group_mem.mp hj) k
  apply Finset.disjoint_left.mp d (((r.item a).group.spec u).key x)
  have e : ((r.item a).group.spec v).id y = ((r.item a).group.spec u).id x := own_inj a eq
  rw [←e]
  exact ((r.item a).group.spec v).key y

theorem program (h : ∀ a, (r.item a).OK) (p : A → Q → Instruction)
    (ok : ∀ a, ∀ k∈(r.item a).group.live,
      Order (r.item a).current (F a) ((r.item a).group.spec k) (p a k)) :
    Program r.live (total V F) r.group (fun k => p k.1 k.2) := by
  refine ⟨?_,apart_mode h,?_⟩
  · rintro ⟨a,i⟩ hi; exact shape h _ _ (group_mem.mp hi)
  rintro ⟨a,i⟩ hi o u
  specialize ok a i (group_mem.mp hi) o u
  refine ⟨?_,fun v => live_mem.mpr (ok.2 v)⟩
  change Allowed ((tagMode a _).flags _) _
  rw [flags_eq]
  exact ok.1

def pulled [Fintype Q] (X : Finset (Id A Q V)) (a : A) : Finset Q :=
  Finset.univ.filter fun i => own a i∈X

variable [Fintype Q] {Z : LiveSet V (Id A Q V)} {o : A × Q → Outcome}

omit [Fintype A] in
theorem pull_mem : i ∈ pulled Z.used a ↔ own a i ∈ Z.used := by simp [pulled]

theorem pull_total (h : Z.used ⊆ r.live.used) : total V (pulled Z.used) = Z.used := by
  apply Finset.Subset.antisymm
  · intro i hi
    obtain ⟨b,j,hj,rfl⟩ := mem_local hi
    exact pull_mem.mp hj
  intro i hi
  obtain ⟨a,x,_,eq⟩ := mem_local (h hi)
  rw [←eq] at hi ⊢
  exact mem_total.mpr (pull_mem.mpr hi)

omit [Fintype Q] in
theorem rewrite_eq (r : Rack A Q V) (a : A) (m : Mode Q Q) (o : Outcome) (x : Role) :
    (tagMode a m).rewire r.live o x =
      Problem.embed (r.pos a) (m.rewire (r.item a).current o x) := by
  cases o <;> cases x <;> rfl

theorem backward (h : Reply r.live Z (total V F) r.group o) (a : A) :
    Translated (r.item a) (r.pos a) (F a) (pulled Z.used a) (fun i => o (a,i))
      (fun i => Z.net.ends (own a i)) := by
  constructor
  · intro k hk
    let m := (r.item a).group.spec k
    have t : LocalReply r.live Z (total V F) (tagMode a m) (o (a,k)) :=
      h.here (a,k) (group_mem.mpr hk)
    have z := t.rule
    rw [flags_eq] at z
    refine ⟨z,fun e => live_mem.mp (t.right e),?_,?_⟩
    · intro x
      rw [pull_mem]
      change (tagMode (V:=V) a m).id x ∈ Z.used ↔ _
      rw [t.kept]
      change keepRole _ _ (own (V:=V) a (m.id x) ∈ total V F) ↔ _
      rw [mem_total]
    exact fun x => (t.ends x).trans (rewrite_eq r a m _ x)
  intro i ext
  have quiet : ∀ k∈r.group.live, own a i ∉ (r.group.spec k).keys := by
    rintro ⟨b,j⟩ hj h'
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp h'
    have e : b=a := congrArg Prod.fst (Sum.inl.inj eq)
    subst b
    have e : ((r.item a).group.spec j).id t = i := own_inj a eq
    exact ext j (group_mem.mp hj) (e ▸ ((r.item a).group.spec j).key t)
  obtain ⟨v,w⟩ := h.there _ quiet
  exact ⟨pull_mem.trans (v.trans mem_total),w⟩

omit [Fintype Q] in
theorem no_extra (ready : ∀ a, (r.item a).OK) (h : Reply r.live Z (total V F) r.group o) :
    Z.used ⊆ r.live.used := by
  intro i hi
  by_cases n : ∃ k∈r.group.live, i∈(r.group.spec k).keys
  · obtain ⟨⟨a,k⟩,hk,u⟩ := n
    exact (h.here _ hk).subset (shape ready a k (group_mem.mp hk)) h.subset u hi
  push Not at n
  exact h.subset ((h.there _ n).1.mp hi)

end ST.Rack
