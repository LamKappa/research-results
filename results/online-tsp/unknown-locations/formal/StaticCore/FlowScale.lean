import StaticCore.FlowIterate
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

variable {k : I → Nat}

omit de fe dv fv in
theorem Unary.remaining (h : Unary n s k) {q : I → Nat} (j : Ready n s q) :
    Unary n s (fun i => k i-q i) := by
  have u := (h.asList.drop j).unary
  simp only [List.length_drop,List.length_replicate] at u
  exact u

def level {E : Type} (w : E → Nat) (depth j : Nat) := fun e => w e/2^(depth-j)
omit de fe dv fv in
theorem level_from {A : Type} (w : A → Nat) {k j : Nat} (h : j<k) :
    Flow.reduce (level w k (j+1))=level w k j := by
  funext e
  rw [Flow.reduce,level,level,Nat.div_div_eq_div_mul,←Nat.pow_succ,show (k-(j+1)).succ=k-j by omega]

theorem Atlas.lift (g : Atlas n s vs l p w) (ha : Calc n s a) (hb : Calc n s b)
    (fuel : Unary n s k) :
    Calc n s (fun i => cutTable (vs i) (l i)
      (liftAll (vs i) (p i) (l i) (a i) (b i) (k i) (w i))) := by
  let run := fun i j => liftAll (vs i) (p i) (l i) (a i) (b i) j (level (w i) (k i) j)
  let F := fun i j => cutTable (vs i) (l i) (run i j)
  have zero : Apply n s (fun i (_ : E i) => (0:Int)) :=
    (ha.code.const (0:Int)).calc.constant
  have init := (ha.code.const 0).calc.pair ((g.edges.data.save zero).pair (g.vert.data.save ha.atPoint))
  have cap := (Bounded.const n 1).plus (fuel.bound.times
    ((Bounded.const n 2).plus ((g.edges.unary.bound.plus (Bounded.const n 1)).times
    (((Bounded.const n 2).times g.vert.unary.bound).plus (Bounded.const n 2)))))
  have lev : Calc n s (fun i => F i (k i)) := by
    apply fuel.walk F init (bounded_measure g.vert g.edges cap)
    · intro i j e
      exact cut_width _ _ _ (lift_width (vs i) (p i) (l i) (level (w i) (k i) j) (a i) (b i) j)
        (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ e))
    · intro J z v j less ctx ticks prev
      have t := g.pull v ctx
      have den := (((fuel.reindex v).after ctx).remaining (ticks.add (ticks.const 1))).powTwo
      let rates := fun i => level (w (v i)) (k (v i)) (j i+1)
      have map : Atlas (fun i => n (v i)) z (fun i => vs (v i)) (fun i => l (v i))
          (fun i => p (v i)) rates := by
        refine ⟨t.vert,t.edges,t.ends,?_⟩
        intro K z' f x q u
        exact ((t.costs f x q u).use.div (den.pull f q)).calc
      have prevFlow := t.edges.lookup (f:=fun i => (run (v i) (j i)).flow) prev.snd.fst
        (ticks.const (0:Int)).calc
      have twice : Apply (fun i => n (v i)) z (fun i => growFlow (run (v i) (j i)).flow) := by
        intro K z' f x q u
        exact ((q.const (2:Int)).intMul (prevFlow f x q u).use).calc
      have limit := t.edges.unary.plus (v:=fun _ => 1) (ticks.const [()])
      have h := map.exhaust (ha.pull v ctx) (hb.pull v ctx) twice
        ((ticks.const 2).mul prev.fst.use) limit
      exact h.same (fun i => by
        simp only [F,run,rates,liftAll,level_from _ (less i)];rfl)
  have h (i) : level (w i) (k i) (k i)=w i := by funext e;simp [level]
  exact lev.same (fun i => by simp only [F,run,h])

theorem Atlas.maxCut (g : Atlas n s vs l p w) (ha : Calc n s a) (hb : Calc n s b) :
    Calc n s (fun i => save (vs i) (bitMax (vs i) (p i) (l i) (w i) (a i) (b i)).cut) :=
  (g.lift ha hb (g.edges.data.total g.costs).digitCount).snd.snd
end OnlineRTSP.Bit
