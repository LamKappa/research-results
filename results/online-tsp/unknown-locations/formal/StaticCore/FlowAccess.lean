import StaticCore.FlowWidth
namespace OnlineRTSP.Bit
open Stack Stored Flow Network Join

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V E : I → Type}
    [cv : ∀ i, Codec (V i)] [ce : ∀ i, Codec (E i)]
    {vs : ∀ i, List (V i)} {l : ∀ i, List (E i)}
    {p : ∀ i, Instance (V i) (E i)} {w : ∀ i, E i → Nat}
    {f : ∀ i, Current (E i)} {m : ∀ i, Frontier (V i) (E i)}
    {u : ∀ i, V i} {j : ∀ i, E i}

structure Atlas (n : I → Nat) (s : I → Expr) (vs : ∀ i, List (V i)) (l : ∀ i, List (E i))
    (p : ∀ i, Instance (V i) (E i)) (w : ∀ i, E i → Nat) : Prop where
  vert : Pool n s vs
  edges : Pool n s l
  ends : Apply n s (fun i => (p i).ends)
  costs : Apply n s w

theorem Atlas.pull (g : Atlas n s vs l p w) (a : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (a j)) z (fun j => s (a j))) :
    Atlas (fun j => n (a j)) z (fun j => vs (a j)) (fun j => l (a j))
      (fun j => p (a j)) (fun j => w (a j)) :=
  ⟨g.vert.pull a ctx,g.edges.pull a ctx,g.ends.pull a ctx,g.costs.pull a ctx⟩

theorem Atlas.current (g : Atlas n s vs l p w) (t : Apply n s f) :
    Bounded n (fun i => width (Stored.save (l i) (f i))) :=
  (g.edges.data.save t).bound

theorem Calc.baseCost (g : Pool n s l) (f : ∀ i, Current (E i)) (i : I) :
    FlowCost (f i) (width (Stored.save (l i) (f i))) :=
  ⟨fun e => Nat.le_trans (iwidth (f i e)).1 (saved_at (f i) (g.full i e))⟩

def OpenTable (n : I → Nat) (s : I → Expr) (vs : ∀ i, List (V i)) (l : ∀ i, List (E i))
    (m : ∀ i, Frontier (V i) (E i)) :=
  Calc n s (fun i => flowTable (vs i) (l i) (m i))

theorem OpenTable.pull (t : OpenTable n s vs l m) (a : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (a j)) z (fun j => s (a j))) :
    OpenTable (fun j => n (a j)) z (fun j => vs (a j)) (fun j => l (a j))
      (fun j => m (a j)) := Calc.pull t a ctx

theorem OpenTable.ofParts (g : Atlas n s vs l p w) (seen : Apply n s (fun i => (m i).seen))
    (path : Apply n s (fun i (x : V i × E i) => (m i).path x.1 x.2)) :
    OpenTable n s vs l m := by
  have rows : Calc n s (fun i => save (vs i) (fun x => save (l i) ((m i).path x))) := by
    apply g.vert.data.save
    intro J z v x ctx a
    apply (g.edges.data.pull v ctx).save
    intro K z' e j q b
    exact path (fun t => v (e t)) (fun t => (x (e t),j t)) (ctx.pull e q) ((a.pull e q).pair b)
  exact (g.vert.data.save seen).pair rows

variable [∀ i, DecidableEq (V i)] [∀ i, Faithful (V i)]

theorem OpenTable.flags (t : OpenTable n s vs l m) (g : Atlas n s vs l p w) :
    Apply n s (fun i => (m i).seen) :=
  g.vert.lookup (Calc.fst t) (g.vert.data.code.const false).calc

theorem Atlas.begin (g : Atlas n s vs l p w) (a : Calc n s u) (q : Apply n s f) :
    OpenTable n s vs l (fun i => beginSearch (f i) (u i)) := by
  apply OpenTable.ofParts g
  · intro J z v x ctx b
    exact (b.eq (a.pull v ctx)).calc
  · intro J z v x ctx b
    exact q v (fun j => (x j).2) ctx b.snd

theorem Atlas.candidate (g : Atlas n s vs l p w) (q : Apply n s f)
    (t : OpenTable n s vs l m) :
    Calc n s (fun i => (l i).find? (available (p i) (w i) (f i) (m i).seen)) := by
  apply g.edges.data.find
  intro z a ctx
  have e := g.ends Visit.i (fun j => j.a) ctx a
  have flags := (t.flags g).pull Visit.i ctx
  have left := (flags.atArg e.fst).use
  have right := (flags.atArg e.snd).use
  have money := (g.costs Visit.i (fun j => j.a) ctx a).use.toInt
  have val := (q Visit.i (fun j => j.a) ctx a).use
  exact ((left.and right.not).and (val.intLt money)).or
    ((right.and left.not).and (money.intNeg.intLt val))

variable [∀ i, DecidableEq (E i)] [∀ i, Faithful (E i)]

theorem OpenTable.path (t : OpenTable n s vs l m) (g : Atlas n s vs l p w)
    (a : Calc n s u) :
    Apply n s (fun i => (m i).path (u i)) := by
  have nil : Calc n s (fun i => ([] : Table (E i) Int)) :=
    PT.const g.edges.data.input .tip
  have rows := g.vert.lookup (f:=fun i x => save (l i) ((m i).path x)) (Calc.snd t) nil
  exact g.edges.lookup (rows.atArg a) (a.code.const (0:Int)).calc

end OnlineRTSP.Bit
