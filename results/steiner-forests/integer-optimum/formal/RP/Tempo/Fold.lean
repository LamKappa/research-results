import RP.Tempo.Traversal

namespace Tempo
open QCode
variable {I : Type} {A B : I → Type}
structure Tail (l : (i : I) → List (A i)) where
  i : I
  t : List (A i)
  sub : t <:+ l i
structure Turn (l : (i : I) → List (A i)) where
  i : I
  a : A i
  t : List (A i)
  sub : a::t <:+ l i

variable {l : (i:I) → List (A i)} {x : I → Word}
    {v : (i:I) → B i} {f : (i:I) → A i → B i → B i}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] {m : Scale}
def summary (v : (i:I) → B i) (f : (i:I) → A i → B i → B i)
    (a : Turn l) := a.t.foldr (f a.i) (v a.i)

def inlet (x : I → Word) (v : (i:I) → B i) (f : (i:I) → A i → B i → B i)
    (a : Turn l) := ask (x a.i) (word a.a) (word (summary v f a))

def Tame (m : Scale) (x : I → Word) (v : (i:I) → B i)
    (l : (i:I) → List (A i)) (f : (i:I) → A i → B i → B i) :=
  Small (fun t : Tail l => m.size (x t.i))
    (fun t => room m (t.t.foldr (f t.i) (v t.i)))

theorem Ready.fold (hx : Ready m x l) (hi : Ready m x v) (hb : Tame m x v l f)
    (hs : Ready m (fun a : Turn l => inlet x v f a)
      (fun a => f a.i a.a (summary v f a))) :
    Ready m x (fun i => (l i).foldr (f i) (v i)) := by
  let s := fun i => m.size (x i)
  obtain ⟨k,hk⟩ := hb
  let N := fun i => s i + room m (l i) + room m (v i) + (s i+2)^k
  have bound : Small s N :=
    (((Small.refl s).add hx.space).add hi.space).add
      (((Small.refl s).add (Small.const _ 2)).pow k)
  have hx0 (i : I) : m.size (x i) ≤ N i := by unfold N s;omega
  have hl (i : I) : room m (l i) ≤ N i := by unfold N;omega
  have hv (i : I) : room m (v i) ≤ N i := by unfold N;omega
  have hk' (i : I) (t : List (A i)) (ht : t <:+ l i) :
      room m (t.foldr (f i) (v i)) ≤ N i := by
    have h : room m (t.foldr (f i) (v i)) ≤ (s i+2)^k := hk ⟨i,t,ht⟩
    unfold N;omega
  obtain ⟨q,b,c⟩ := hs.use
  let T := fun i => (10+5*N i)^c.choose
  have inner (i : I) (a : A i) (t : List (A i)) (ht : a::t <:+ l i) :
      let w := q.run m (ask (x i) (word a) (word (t.foldr (f i) (v i))))
      w.1 = word (f i a (t.foldr (f i) (v i))) ∧ w.2 ≤ T i := by
    let r : Turn l := ⟨i,a,t,ht⟩
    refine ⟨b r,(c.choose_spec r).trans (Nat.pow_le_pow_left ?_ _)⟩
    change m.size (ask (x i) (word a) (word (t.foldr (f i) (v i)))) + 2 ≤ 10 + 5*N i
    have hm := room.ask_le m (x i) (word a) (word (t.foldr (f i) (v i)))
    have h1 := hx0 i
    have h2 := (room.letter m a t).trans ((room.part m ht).trans (hl i))
    have h3 := hk' i t ((List.suffix_cons a t).trans ht)
    unfold room at h2 h3
    omega
  let y := fun i => ask (x i) (word (v i)) (word (l i))
  have hy : Fast m x y := (Fast.self _ _).both (hi.use.both hx.use)
  have hbound : Small (fun i => m.size (y i)) N :=
    (Small.mono (Small.refl _) (fun i => m.left (x i) _)).trans bound
  let ans := fun i => word ((l i).foldr (f i) (v i))
  have hxy (i : I) : let w := Program.run m (.walk q) (y i)
      w.1 = ans i ∧ w.2 ≤ ((l i).length + 1)*(T i+(10+6*N i)^8) + m.fee (y i) (ans i) := by
    have h := scale_walk (hx0 i) (hv i) (hl i) (hk' i) (inner i)
      (l i) (word (l i)).length (List.suffix_refl _) le_rfl
    simp only [Program.run,y,ask,first_pair,rest_pair,pay]
    exact ⟨h.1,by rw [h.1];exact Nat.add_le_add_right h.2 _⟩
  apply hy.thenDo
  refine ⟨.walk q,fun i => (hxy i).1,?_⟩
  have ht : Small (fun i => m.size (y i)) T :=
    ((Small.const _ 10).add ((Small.const _ 5).mul hbound)).pow _
  have hh := ((Small.const _ 10).add ((Small.const _ 6).mul hbound)).pow 8
  have hlen := hbound.mono (g:=fun i => (l i).length) fun i => (room.count m _).trans (hl i)
  have hmeas : Measured (fun i => m.size (y i)) m ans :=
    hbound.mono (fun i => hk' i _ (List.suffix_refl _))
  exact (((hlen.add (Small.const _ 1)).mul (ht.add hh)).add
    ((Measured.unit y).toll hmeas)).mono fun i => (hxy i).2

end Tempo
