import RP.Tempo.Fold
namespace Tempo
open QCode
variable {I J : Type} {A B : I → Type} {m : Scale}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {l : (i:I) → List (A i)} {x : I → Word} {y : J → Word}
    {v : (i:I) → B i} {z : (i:I) → A i}
    {f : (i:I) → A i → B i → B i} {j : J → I}

/-- The original input is accessible on the refined family. -/
def Refines (m : Scale) (x : I → Word) (y : J → Word) (j : J → I) :=
  Fast m y (fun i => x (j i))
theorem Refines.get (h : Refines m x y j) : Fast m y (fun i => x (j i)) := h

theorem Ready.via (h : Ready m x z) (r : Refines m x y j) :
    Ready m y (fun i => z (j i)) := r.get.thenDo (h.use.pull j)

theorem Refines.comp {K : Type} {w : K → Word} {i : K → J}
    (r : Refines m x y j) (q : Refines m y w i) :
    Refines m x w (fun n => j (i n)) := q.get.thenDo (r.get.pull i)

theorem Turn.access (x : I → Word) (v : (i:I) → B i)
    (l : (i:I) → List (A i)) (f : (i:I) → A i → B i → B i) :
    Refines m x (fun a : Turn l => inlet x v f a) Turn.i := by
  exact Fast.left (z:=fun a => pair (word a.a) (word (summary v f a))) (Fast.self ..)

theorem Turn.top (x : I → Word) (v : (i:I) → B i)
    (l : (i:I) → List (A i)) (f : (i:I) → A i → B i → B i) :
    Ready m (fun a : Turn l => inlet x v f a) (fun a => a.a) :=
  Fast.left (z:=fun a => word (summary v f a))
    (Fast.right (y:=fun a => x a.i) (Fast.self ..))

theorem Turn.bottom (x : I → Word) (v : (i:I) → B i)
    (l : (i:I) → List (A i)) (f : (i:I) → A i → B i → B i) :
    Ready m (fun a : Turn l => inlet x v f a) (fun a => summary v f a) :=
  Fast.right (y:=fun a => word a.a)
    (Fast.right (y:=fun a => x a.i) (Fast.self ..))

omit [(i : I) → QCode (A i)] in
theorem Turn.mem (a : Turn l) : a.a ∈ l a.i := a.sub.subset List.mem_cons_self

structure Element (l : (i:I) → List (A i)) where
  i : I
  a : A i
  mem : a ∈ l i
def atItem (x : I → Word) (t : Element l) := pair (x t.i) (word t.a)

theorem Element.access (x : I → Word) (l : (i:I) → List (A i)) :
    Refines m x (fun t : Element l => atItem x t) Element.i :=
  Fast.left (z:=fun t => word t.a) (Fast.self ..)

theorem Element.top (x : I → Word) (l : (i:I) → List (A i)) :
    Ready m (fun t : Element l => atItem x t) (fun t => t.a) :=
  Fast.right (y:=fun t => x t.i) (Fast.self ..)

theorem Ready.children (h : Ready m x l) :
    Measured (fun t : Element l => m.size (x t.i)) m (atItem x) := by
  have u : Measured (fun t : Element l => m.size (x t.i)) m (fun t => word t.a) :=
    (h.space.pull Element.i).mono fun t => room.member m t.mem
  exact (Measured.unit (fun t : Element l => x t.i)).pair_up u

theorem Ready.lengthBound (h : Ready m x l) :
    Small (fun i => m.size (x i)) (fun i => (l i).length) :=
  h.space.mono fun _ => room.count m _

theorem Ready.induct (hx : Ready m x l) (hi : Ready m x v)
    (hb : Tame m x v l f)
    (step : ∀ {J : Type} {j : J → I} {y : J → Word},
     Refines m x y j → ∀ (a : (i:J) → A (j i)) (b : (i:J) → B (j i)),
     Ready m y a → Ready m y b → (∀ i,a i ∈ l (j i)) →
     Ready m y (fun i => f (j i) (a i) (b i))) :
    Ready m x (fun i => (l i).foldr (f i) (v i)) :=
  hx.fold hi hb (step (Turn.access ..) _ _ (Turn.top ..) (Turn.bottom ..) Turn.mem)

end Tempo
