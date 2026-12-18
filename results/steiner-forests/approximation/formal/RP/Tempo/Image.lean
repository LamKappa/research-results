import RP.Tempo.Search
namespace Tempo
open QCode
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {p : ∀ i,A i → Prop}
    {q : ∀ i,B i → Prop} {w : ∀ i,A i}

structure Arg (p : ∀ i,A i → Prop) where
  i : I
  a : A i
  legal : p i a

def enriched (x : I → Word) (v : Arg p) := pair (x v.i) (word v.a)
theorem Arg.old (p : ∀ i,A i → Prop) (m : Scale) (x : I → Word) :
    Refines m x (fun v : Arg p => enriched x v) Arg.i :=
  Fast.left (z:=fun v => word v.a) (Fast.self ..)
theorem Arg.here (p : ∀ i,A i → Prop) (m : Scale) (x : I → Word) :
    Ready m (fun v : Arg p => enriched x v) (fun v => v.a) :=
  Fast.right (y:=fun v => x v.i) (Fast.self ..)

theorem Capped.image (h : Capped m x p) (f : ∀ i,A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready m y a → (∀ i,p (j i) (a i)) →
      Ready m y (fun i => f (j i) (a i))) :
    Capped m x (fun i b => ∃ a,p i a ∧ f i a=b) := by
  obtain ⟨s,hs,hv⟩ := h
  have hu : Measured (fun v : Arg p => m.size (x v.i)) m (fun v => word v.a) :=
    (hs.pull Arg.i).mono (fun v => hv _ _ v.legal)
  have hm : Measured (fun v : Arg p => m.size (x v.i)) m (enriched x) :=
    (Measured.unit (fun v : Arg p => x v.i)).pair_up hu
  have hz := body (Arg.old p m x) _ (Arg.here ..) Arg.legal
  obtain ⟨k,hk⟩ := hz.use.bound hm
  refine ⟨_,Small.pow ((Small.refl _).add (Small.const _ 2)) k,?_⟩
  rintro i b ⟨a,ha,rfl⟩
  exact hk ⟨i,a,ha⟩

theorem Capped.present {q : ∀ i,Option (A i) → Prop} (h : Capped m x q) :
    Capped m x (fun i a => q i (some a)) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,fun i a ha => le_trans ?_ (he i _ ha)⟩
  change m.size (word a) ≤ m.size (0::word a)
  rw [Scale.more]
  exact Nat.le_add_left ..

theorem Capped.getSome (h : Capped m x p) (f : ∀ i,A i → Option (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready m y a → (∀ i,p (j i) (a i)) →
      Ready m y (fun i => f (j i) (a i))) :
    Capped m x (fun i b => ∃ a,p i a ∧ f i a=some b) :=
  (h.image f body).present

theorem Capped.single (hw : Ready m x w) : Capped m x (fun i a => a=w i) :=
  ⟨_,hw.space,fun _ _ h => le_of_eq (congrArg (room m) h)⟩

end Tempo
