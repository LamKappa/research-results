import Word3.QuickBinary

set_option autoImplicit false
namespace Word3.Ram

variable {X Y : Type} {C : Context X} {E : Context Y}
  {f g : X → ℤ} {u v : X → ℕ}

structure Embeds (E : Context Y) (C : Context X) (π : Y → X) : Prop where
  n : ∀ y, E.n y = C.n (π y)
  first : C.first ≤ E.first
  fence : ∀ y, E.fence y = C.fence (π y)
  ready : ∀ {y D m}, E.ready y D m → C.ready (π y) D m

theorem Embeds.value {π : Y → X} (i : Embeds E C π) (h : Fast C f) :
    Fast E (fun y => f (π y)) :=
  h.pull π i.n i.first (fun y => (i.fence y).le) i.ready fun {y _ _} _ h =>
    (i.fence y).symm.le.trans h

theorem Embeds.nat {π : Y → X} (i : Embeds E C π) (h : NatFast C u) :
    NatFast E (fun y => u (π y)) := i.value h

theorem Embeds.tiny {π : Y → X} (i : Embeds E C π) (h : Tiny C.n u) :
    Tiny E.n (fun y => u (π y)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun y => by rw [i.n];exact hk _⟩

theorem Embeds.bound {π : Y → X} (i : Embeds E C π) (h : Bound C.n u) :
    Bound E.n (fun y => u (π y)) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun y => by rw [i.n];exact hk _⟩

def Context.under (C : Context X) (P : X → Prop) : Context {x // P x} where
  n := fun y => C.n y.1
  first := C.first
  fence := fun y => C.fence y.1
  ready := fun y => C.ready y.1
  stable := fun h k => C.stable h k

theorem Context.enter (C : Context X) (P : X → Prop) :
    Embeds (C.under P) C Subtype.val :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h⟩

theorem Fast.port (i : NatFast C u)
    (value : ∀ {x D m}, C.ready x D m → u x < D.length ∧ D.input (u x) = f x)
    (hw : Bound C.n fun x => (f x).natAbs) : Fast C f := by
  refine ⟨hw,?_⟩
  obtain ⟨w,hw⟩ := hw
  intro a ha
  obtain ⟨p⟩ := Fast.program i a ha
  refine ⟨.seq p.code (.atom (.input a a)),p.finish,p.large,p.clock+17+1,p.word+w,?_⟩
  intro x D m h
  obtain ⟨n,t,hr,ht,hk,hv⟩ := p.run (h.weaken le_rfl (Nat.le_add_right ..))
  obtain ⟨hi,he⟩ := value h.data
  have slot := h.addr p.large
  have acc : (Instr.input a a).access D.words D.length n := ⟨slot,slot,by omega,by omega⟩
  have v : (Instr.input a a).value D.input n = f x := by simp [Instr.value,hv,he]
  have ww := (hw x).trans (h.width (Nat.le_add_left ..))
  refine ⟨_,_,.seq hr (.atom acc (v ▸ ww)),?_,hk.trans (Keep.store _ _ le_rfl p.large),
    (set_same ..).trans v⟩
  rw [Nat.add_assoc t 16 1]
  exact plus_bound (d:=17) (bits_two _) ht (fixed (bits_two _) 17)

theorem Fast.load (i : NatFast C u)
    (value : ∀ {x D m}, C.ready x D m → u x < D.words ∧ m (u x) = f x)
    (hw : Bound C.n fun x => (f x).natAbs) : Fast C f := by
  refine ⟨hw,?_⟩
  intro a ha
  obtain ⟨p⟩ := Fast.program i a ha
  refine ⟨.seq p.code (.atom (.load a a)),p.finish,p.large,p.clock+17+1,p.word,?_⟩
  intro x D m h
  obtain ⟨n,t,hr,ht,hk,hv⟩ := p.run h
  obtain ⟨hi,he⟩ := value (h.after hr hk ha le_rfl).data
  have slot := h.addr p.large
  have acc : (Instr.load a a).access D.words D.length n := ⟨slot,slot,by omega,by omega⟩
  have v : (Instr.load a a).value D.input n = f x := by simp [Instr.value,hv,he]
  have ww : ((Instr.load a a).value D.input n).natAbs ≤ D.limit := hr.safe h.valid _
  refine ⟨_,_,.seq hr (.atom acc ww),?_,hk.trans (Keep.store _ _ le_rfl p.large),
    (set_same ..).trans v⟩
  rw [Nat.add_assoc t 16 1]
  exact plus_bound (d:=17) (bits_two _) ht (fixed (bits_two _) 17)

theorem NatFast.port (i : NatFast C u)
    (value : ∀ {x D m}, C.ready x D m → u x < D.length ∧ D.input (u x) = (v x:ℤ))
    (hw : Bound C.n v) : NatFast C v :=
  Fast.port i value (by simpa)

theorem NatFast.load (i : NatFast C u)
    (value : ∀ {x D m}, C.ready x D m → u x < D.words ∧ m (u x) = (v x:ℤ))
    (hw : Bound C.n v) : NatFast C v :=
  Fast.load i value (by simpa)

end Word3.Ram
