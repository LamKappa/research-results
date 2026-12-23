import StaticCore.FlowAccess
namespace OnlineRTSP.Bit
open Stack Stored Flow Network Join

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [ce : ∀ i, Codec (E i)]
    [dv : ∀ i, DecidableEq (V i)] [de : ∀ i, DecidableEq (E i)]
    [fv : ∀ i, Faithful (V i)] [fe : ∀ i, Faithful (E i)]
    {vs : ∀ i, List (V i)} {l : ∀ i, List (E i)}
    {p : ∀ i, Instance (V i) (E i)} {w : ∀ i, E i → Nat}
    {f : ∀ i, Current (E i)} {m : ∀ i, Frontier (V i) (E i)}
    {a b : ∀ i, V i} {j : ∀ i, E i}


theorem OpenTable.next (h : OpenTable n s vs l m) (g : Atlas n s vs l p w)
    (hit : Calc n s j) :
    OpenTable n s vs l (fun i => Flow.grow (p i) (m i) (j i)) := by
  have legs := g.ends.atArg hit
  have begin := ((h.flags g).atArg legs.fst).use
  have fromV : Calc n s (fun i => startOf (p i) (m i) (j i)) :=
    Calc.ifThen begin legs.fst legs.snd
  have toV : Calc n s (fun i => nextAt (p i) (m i) (j i)) :=
    Calc.ifThen begin legs.snd legs.fst
  have delta : Ready n s (fun i => Flow.bump (p i) (m i) (j i)) :=
    begin.ite (hit.code.const 1) (hit.code.const (-1))
  have old := h.path g fromV
  have paid := (old.atArg hit).use.intAdd delta
  apply OpenTable.ofParts g
  · intro J z f v ctx x
    exact (((h.flags g) f v ctx x).use.or (x.eq (toV.pull f ctx))).calc
  · intro J z f v ctx x
    have test := x.fst.eq (toV.pull f ctx)
    have changed := x.snd.eq (hit.pull f ctx)
    have was := (old.pull f ctx).atArg x.snd
    have stay := ((h.pull f ctx).path (g.pull f ctx) x.fst).atArg x.snd
    have cost := Calc.ifThen changed (paid.pull f ctx).calc was
    exact (Calc.ifThen test cost stay).same (fun i => by simp [Flow.grow];split <;> rfl)

theorem Atlas.advance (g : Atlas n s vs l p w) (q : Apply n s f)
    (h : OpenTable n s vs l m) :
    OpenTable n s vs l (fun i => firstAdvance (p i) (l i) (w i) (f i) (m i)) := by
  have selected := g.candidate q h
  exact selected.option (fun i hit => flowTable (vs i) (l i)
      ((hit.map (Flow.grow (p i) (m i))).getD (m i))) h
    (fun u _ _ ctx v => (h.pull u ctx).next (g.pull u ctx) v)

theorem Atlas.search (g : Atlas n s vs l p w) (q : Apply n s f) (root : Calc n s a) :
    OpenTable n s vs l (fun i => sweep (p i) (l i) (w i) (f i)
      (vs i).length (beginSearch (f i) (a i))) := by
  let S := fun i k => sweep (p i) (l i) (w i) (f i) k (beginSearch (f i) (a i))
  let F := fun i k => flowTable (vs i) (l i) (S i k)
  have C := g.current q
  have m := C.plus ((Bounded.const n 2).times g.vert.unary.bound)
  have arcs := foot g.edges.bound (((Bounded.const n 4).times m).plus (Bounded.const n 5))
  have cap := ((foot g.vert.bound (Bounded.const n 3)).plus (foot g.vert.bound arcs)).plus (Bounded.const n 1)
  apply g.vert.unary.walk F (g.begin root q) cap
  · intro i k hk
    have r := Calc.baseCost g.edges f i
    have z := sweep_size (p i) (l i) (w i) (f i)
      (m:=beginSearch (f i) (a i)) (b:=width (save (l i) (f i))) (fun _ => r) k
    have t : PathCost (S i k) (width (save (l i) (f i))+2*(vs i).length) :=
      fun x => ⟨fun j => Nat.le_trans ((z x).value j) (by omega)⟩
    exact frontier_size t (vs i) (l i)
  · intro J z v k _ ctx _ state
    have h := (g.pull v ctx).advance (q.pull v ctx)
      (m:=fun j => S (v j) (k j)) state
    apply Calc.same h
    intro t
    simp only [F,S,←sweep_eq,repeatN]

end OnlineRTSP.Bit
