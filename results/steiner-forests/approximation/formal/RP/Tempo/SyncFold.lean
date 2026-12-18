import RP.Tempo.SyncRun

namespace Tempo.Joint
open QCode
variable {I : Type} {A B : I → Type}
variable {l : (i:I) → List (A i)} {x : I → Word}
    {v : (i:I) → B i} {f : (i:I) → A i → B i → B i}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] {m : I → Scale}
def Tame (m : I → Scale) (x : I → Word) (v : (i:I) → B i)
    (l : (i:I) → List (A i)) (f : (i:I) → A i → B i → B i) :=
  Small (fun t : Tail l => (m t.i).size (x t.i))
    (fun t => room (m t.i) (t.t.foldr (f t.i) (v t.i)))

theorem Ready.fold (hx : Ready m x l) (hi : Ready m x v) (hb : Tame m x v l f)
    (hs : Ready (m ∘ Turn.i) (fun a : Turn l => inlet x v f a)
      (fun a => f a.i a.a (summary v f a))) :
    Ready m x (fun i => (l i).foldr (f i) (v i)) := by
  let s := fun i => (m i).size (x i)
  obtain ⟨k,hk⟩ := hb
  let N := fun i => s i + room (m i) (l i) + room (m i) (v i) + (s i+2)^k
  have bound : Small s N :=
    (((Small.refl s).add hx.space).add hi.space).add
      (((Small.refl s).add (Small.const _ 2)).pow k)
  have hx0 (i : I) : (m i).size (x i) ≤ N i := by unfold N s;omega
  have hl (i : I) : room (m i) (l i) ≤ N i := by unfold N;omega
  have hv (i : I) : room (m i) (v i) ≤ N i := by unfold N;omega
  have hk' (i : I) (t : List (A i)) (ht : t <:+ l i) :
      room (m i) (t.foldr (f i) (v i)) ≤ N i := by
    have h : room (m i) (t.foldr (f i) (v i)) ≤ (s i+2)^k := hk ⟨i,t,ht⟩
    unfold N;omega
  obtain ⟨q,⟨b,c⟩,plain⟩ := hs.use
  let T := fun i => (10+5*N i)^c.choose
  have inner (i : I) (a : A i) (t : List (A i)) (ht : a::t <:+ l i) :
      let w := q.run (m i) (ask (x i) (word a) (word (t.foldr (f i) (v i))))
      w.1 = word (f i a (t.foldr (f i) (v i))) ∧ w.2 ≤ T i := by
    let r : Turn l := ⟨i,a,t,ht⟩
    refine ⟨b r,(c.choose_spec r).trans (Nat.pow_le_pow_left ?_ _)⟩
    change (m i).size (ask (x i) (word a) (word (t.foldr (f i) (v i)))) + 2 ≤ 10 + 5*N i
    have hm := room.ask_le (m i) (x i) (word a) (word (t.foldr (f i) (v i)))
    have h1 := hx0 i
    have h2 := (room.letter (m i) a t).trans ((room.part (m i) ht).trans (hl i))
    have h3 := hk' i t ((List.suffix_cons a t).trans ht)
    unfold room at h2 h3
    omega
  let y := fun i => ask (x i) (word (v i)) (word (l i))
  have hy : Fast m x y := (Fast.self _ _).both (hi.use.both hx.use)
  have hbound : Small (fun i => (m i).size (y i)) N :=
    (Small.mono (Small.refl _) (fun i => (m i).left (x i) _)).trans bound
  let ans := fun i => word ((l i).foldr (f i) (v i))
  have hxy (i : I) : let w := Program.run (m i) (.walk q) (y i)
      w.1 = ans i ∧ w.2 ≤ ((l i).length + 1)*(T i+(10+6*N i)^8) + (m i).fee (y i) (ans i) := by
    have h := scale_walk (hx0 i) (hv i) (hl i) (hk' i) (inner i)
      (l i) (word (l i)).length (List.suffix_refl _) le_rfl
    simp only [Program.run,y,ask,first_pair,rest_pair,pay]
    exact ⟨h.1,by rw [h.1];exact Nat.add_le_add_right h.2 _⟩
  apply hy.thenDo
  refine ⟨.walk q,⟨fun i => (hxy i).1,?_⟩,
    fun i => Plain.fold (l i) (v i) (f i) (x i)
      (fun a t ht => plain ⟨i,a,t,ht⟩)⟩
  have ht : Small (fun i => (m i).size (y i)) T :=
    ((Small.const _ 10).add ((Small.const _ 5).mul hbound)).pow _
  have hh := ((Small.const _ 10).add ((Small.const _ 6).mul hbound)).pow 8
  have hlen := hbound.mono (g:=fun i => (l i).length) fun i => (room.count (m i) _).trans (hl i)
  have hmeas : Measured (fun i => (m i).size (y i)) m ans :=
    hbound.mono (fun i => hk' i _ (List.suffix_refl _))
  exact (((hlen.add (Small.const _ 1)).mul (ht.add hh)).add
    ((Measured.unit y).toll hmeas)).mono fun i => (hxy i).2

end Tempo.Joint

namespace Tempo.Joint
open QCode
variable {I J : Type} {A B : I → Type} {m : I → Scale}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {l : (i:I) → List (A i)} {x : I → Word} {y : J → Word}
    {v : (i:I) → B i} {z : (i:I) → A i}
    {f : (i:I) → A i → B i → B i} {j : J → I}

/-- The original input is accessible on the refined family. -/
def Refines (m : I → Scale) (x : I → Word) (y : J → Word) (j : J → I) :=
  Fast (m ∘ j) y (fun i => x (j i))
theorem Refines.get (h : Refines m x y j) : Fast (m ∘ j) y (fun i => x (j i)) := h

theorem Ready.via (h : Ready m x z) (r : Refines m x y j) :
    Ready (m ∘ j) y (fun i => z (j i)) := r.get.thenDo (h.use.pull j)

theorem Refines.comp {K : Type} {w : K → Word} {i : K → J}
    (r : Refines m x y j) (q : Refines (m ∘ j) y w i) :
    Refines m x w (fun n => j (i n)) := q.get.thenDo (r.get.pull i)

theorem Turn.access (x : I → Word) (v : (i:I) → B i)
    (l : (i:I) → List (A i)) (f : (i:I) → A i → B i → B i) :
    Refines m x (fun a : Turn l => inlet x v f a) Turn.i := by
  exact Fast.left (z:=fun a => pair (word a.a) (word (summary v f a))) (Fast.self ..)

theorem Turn.top (x : I → Word) (v : (i:I) → B i)
    (l : (i:I) → List (A i)) (f : (i:I) → A i → B i → B i) :
    Ready (m ∘ Turn.i) (fun a : Turn l => inlet x v f a) (fun a => a.a) :=
  Fast.left (z:=fun a => word (summary v f a))
    (Fast.right (y:=fun a => x a.i) (Fast.self ..))

theorem Turn.bottom (x : I → Word) (v : (i:I) → B i)
    (l : (i:I) → List (A i)) (f : (i:I) → A i → B i → B i) :
    Ready (m ∘ Turn.i) (fun a : Turn l => inlet x v f a) (fun a => summary v f a) :=
  Fast.right (y:=fun a => word a.a)
    (Fast.right (y:=fun a => x a.i) (Fast.self ..))

theorem Element.access (x : I → Word) (l : (i:I) → List (A i)) :
    Refines m x (fun t : Element l => atItem x t) Element.i :=
  Fast.left (z:=fun t => word t.a) (Fast.self ..)

theorem Element.top (x : I → Word) (l : (i:I) → List (A i)) :
    Ready (m ∘ Element.i) (fun t : Element l => atItem x t) (fun t => t.a) :=
  Fast.right (y:=fun t => x t.i) (Fast.self ..)

theorem Ready.children (h : Ready m x l) :
    Measured (fun t : Element l => (m t.i).size (x t.i)) (m ∘ Element.i) (atItem x) := by
  have u : Measured (fun t : Element l => (m t.i).size (x t.i)) (m ∘ Element.i) (fun t => word t.a) :=
    (h.space.pull Element.i).mono fun t => room.member (m t.i) t.mem
  exact (Measured.unit (fun t : Element l => x t.i)).pair_up u

theorem Ready.lengthBound (h : Ready m x l) :
    Small (fun i => (m i).size (x i)) (fun i => (l i).length) :=
  h.space.mono fun _ => room.count _ _

theorem Ready.induct (hx : Ready m x l) (hi : Ready m x v)
    (hb : Tame m x v l f)
    (step : ∀ {J : Type} {j : J → I} {y : J → Word},
     Refines m x y j → ∀ (a : (i:J) → A (j i)) (b : (i:J) → B (j i)),
     Ready (m ∘ j) y a → Ready (m ∘ j) y b → (∀ i,a i ∈ l (j i)) →
     Ready (m ∘ j) y (fun i => f (j i) (a i) (b i))) :
    Ready m x (fun i => (l i).foldr (f i) (v i)) :=
  hx.fold hi hb (step (Turn.access ..) _ _ (Turn.top ..) (Turn.bottom ..) Turn.mem)

end Tempo.Joint
