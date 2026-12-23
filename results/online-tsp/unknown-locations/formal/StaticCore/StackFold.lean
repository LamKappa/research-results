import StaticCore.TreeCase
namespace OnlineRTSP.Stack

def chain : List Expr → Expr
  | [] => .tip
  | u::us => .node u (chain us)

inductive FoldRel (R : Expr → Expr → Prop) : Expr → List Expr → Expr → Prop where
  | nil (u : Expr) : FoldRel R u [] u
  | more {a u v w l} (first : R (.node a u) v) (rest : FoldRel R v l w) : FoldRel R u (a::l) w

def iteration (d : Code) := Code.loop .park
  (.seq (transfer true .main) (.seq (.put .main true) d))
def computeFold (d : Code) := Code.branch .main .skip .skip
  (.seq (transfer false .park) (iteration d))

def Inside (d : Code) (u : Expr) (l : List Expr) (v : Expr) (n : Nat) : Prop :=
  ∀ x r b k y, Steps (iteration d) ⟨pack u++x,pack (chain l)++r,b,k,y⟩ n
    ⟨pack v++x,r,b,k,y⟩

theorem loop_bound {d : Code} {R : Expr → Expr → Prop} {q : Nat}
    (h : ∀ a b, R a b → ∃ c, Trans d a b c ∧ weight a+weight b+c ≤ q)
    {u v : Expr} {l : List Expr} (rel : FoldRel R u l v) :
    ∃ count, Inside d u l v count ∧ count+weight v ≤ (20*q+10)*weight (chain l)+weight u := by
  induction rel with
  | nil u =>
    refine ⟨1,fun x r b k y => .endZero (l:=r) rfl,?_⟩
    rw [chain,weight_tip,Nat.mul_one];omega
  | @more a u v w l first rest ih =>
    obtain ⟨c,f,cost⟩ := h _ _ first
    obtain ⟨n,g,limit⟩ := ih
    refine ⟨ticks .main a+(1+c)+n+1,?_,?_⟩
    · intro x r b k y
      have f' := f x (pack (chain l)++r) b k y
      simp only [pack,List.cons_append,List.append_assoc] at f'
      rw [chain,pack,List.cons_append,List.cons_append,List.append_assoc]
      exact .more (l:=pack a++(pack (chain l)++r)) rfl
        (.seq (transfer_park .main a (pack u++x) (pack (chain l)++r) b k y)
          (.seq (.put _ .main true) f')) (g x r b k y)
    · rw [chain,weight_node,Nat.mul_succ,Nat.mul_add]
      rw [weight_node] at cost
      have := ticks_le .main a
      omega

theorem fold_bound {d : Code} {R : Expr → Expr → Prop} {q : Nat}
    (h : ∀ a b, R a b → ∃ c, Trans d a b c ∧ weight a+weight b+c ≤ q)
    {u v : Expr} {l : List Expr} (rel : FoldRel R u l v) :
    ∃ count, Trans (computeFold d) (.node (chain l) u) v count ∧
      weight (.node (chain l) u)+weight v+count ≤ (20*q+26)*weight (.node (chain l) u) := by
  obtain ⟨c,run,z⟩ := loop_bound h rel
  refine ⟨ticks .park (chain l)+c+1,?_,?_⟩
  · intro x r b k y
    simp only [pack,List.cons_append,List.append_assoc]
    exact .yes (l:=pack (chain l)++(pack u++x)) rfl
      (.seq (transfer_main .park (chain l) (pack u++x) r b k y) (run x r b k y))
  · have := ticks_le .park (chain l)
    rw [weight_node,Nat.mul_succ,Nat.mul_add,Nat.add_mul, Nat.add_mul]
    rw [Nat.add_mul] at z
    omega

def RelationAt {I J : Type} (idx : J → I) (before after : J → Expr) (i : I)
    (z w : Expr) := ∃ j, idx j=i ∧ before j=z ∧ after j=w

theorem PT.fold {I J : Type} {n : I → Nat} {x init result : I → Expr}
    {l : I → List Expr} {before after : J → Expr}
    (data : PT n x (fun i => chain (l i))) (start : PT n x init)
    (idx : J → I) (step : PT (fun j => n (idx j)) before after)
    (path : ∀ i, FoldRel (RelationAt idx before after i) (init i) (l i) (result i)) :
    PT n x result := by
  have combine := data.pair start
  apply combine.seq
  obtain ⟨p,input⟩ := combine.range
  obtain ⟨d,q,step⟩ := step
  refine ⟨computeFold d,(20*q+26)*p,fun i => ?_⟩
  have h : ∀ a b, RelationAt idx before after i a b →
      ∃ c, Trans d a b c ∧ weight a+weight b+c ≤ q.atN (n i) := by
    rintro _ _ ⟨j,rfl,rfl,rfl⟩
    exact step j
  obtain ⟨c,act,bd⟩ := fold_bound h (path i)
  exact ⟨c,act,Nat.le_trans bd (Nat.mul_le_mul_left _ (input i))⟩

end OnlineRTSP.Stack
