import Candidate.TrialPrice
namespace OnlineRTSP.Circle
open Network
variable {V : Type} {d : Space V} {o v u : V} {l vs : List V} {R h x y p q t s : Rat}
    {a b : List (V × Rat)} {z : V × Rat}


def prefixes : List V → List (V × List V)
  | [] => []
  | x::l => (x,[x])::(prefixes l).map (fun a => (a.1,x::a.2))

theorem prefix_add (l : List V) (x : V) :
    prefixes (l++[x])=prefixes l++[(x,l++[x])] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,prefixes,ih,List.map_append,prefixes];rfl

theorem prefix_count (l : List V) : (prefixes l).length=l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [prefixes,ih]

theorem prefix_length {z : V × List V} (m : z ∈ prefixes l) : z.2.length ≤ l.length := by
  induction l generalizing z with
  | nil => contradiction
  | cons x l ih =>
    rw [prefixes] at m;rcases List.mem_cons.mp m with rfl|k
    · simp
    · obtain ⟨a,b,rfl⟩ := List.mem_map.mp k;exact Nat.succ_le_succ (ih b)

def tagCost (d : Space V) (o : V) (t : Rat) (z : V × List V) := (z.1,t+length d o z.2)

theorem via_parts (d : Space V) (o : V) (l : List V) (t : Rat) :
    (prefixes l).map (tagCost d o t)=stamps d o t l := by
  induction l generalizing t o with
  | nil => rfl
  | cons x l ih =>
    rw [prefixes,List.map_cons,stamps,← ih,List.map_map]
    congr 1
    · exact Prod.ext rfl (by simp [tagCost,next_length,empty_length,Rat.add_zero])
    · apply List.map_congr_left
      intro a _
      simp only [Function.comp_apply,tagCost,next_length,Rat.add_assoc]

end OnlineRTSP.Circle
namespace OnlineRTSP.Bit
open Stack Network Circle
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}

omit dv fv in
theorem Pool.prefixes (base : Pool n s pool) (data : Calc n s l) :
    Calc n s (fun i => Circle.prefixes (l i)) := by
  let P := fun i (t : List (V i)) => (t,Circle.prefixes t)
  have value : Calc n s (fun i => P i (l i)) := by
    have no : Calc n s (fun i => ([] : List (V i))) := PT.const data.input .tip
    have ans : Calc n s (fun i => ([] : List (V i × List (V i)))) := PT.const data.input .tip
    apply data.scan P (no.pair ans)
    · have c := Bounded.const n 1
      have top := data.asDisplay.num.bound
      have limit := seq_budget base.bound top
      have all := seq_budget ((base.bound.plus limit).plus c) top
      apply (((limit.plus all).plus c).reindex Visit.i).le
      intro j;rw [show P j.i j.prev=(j.prev,Circle.prefixes j.prev) from rfl,width_pair]
      have len := j.steps
      have bound (q : List (V j.i)) (size : q.length ≤ (l j.i).length) :
          width q ≤ seqLimit (width (pool j.i)) (l j.i).length :=
        Nat.le_trans (width_list (l:=q) (fun _ _ => width_mem (base.full j.i _)))
          (Nat.add_le_add (Nat.mul_le_mul_left _ size) (Nat.le_refl _))
      apply Nat.add_le_add (Nat.add_le_add (bound _ len) _) (Nat.le_refl _)
      have each (z : V j.i × List (V j.i)) (m : z ∈ Circle.prefixes j.prev) :
          width z ≤ width (pool j.i)+seqLimit (width (pool j.i)) (l j.i).length+1 := by
        rw [show z=(z.1,z.2) from rfl,width_pair]
        exact Nat.add_le_add (Nat.add_le_add (width_mem (base.full j.i _))
          (bound _ (Nat.le_trans (prefix_length m) len))) (Nat.le_refl _)
      exact Nat.le_trans (width_list each)
        (Nat.add_le_add (Nat.mul_le_mul_left _ (by rw [prefix_count];exact len)) (Nat.le_refl _))
    · intro z current prev _
      have list := prev.fst.append current.singleton
      exact (list.pair (prev.snd.append (current.pair list).singleton)).same
        (fun _ => by simp only [P,prefix_add])
  exact value.snd

omit dv fv in
theorem Pool.stamps {t : I → Rat} (base : Pool n s pool) (data : Calc n s l)
    (root : Calc n s o) (clock : Ready n s t) (metric : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => Circle.stamps (d i) (o i) (t i) (l i)) := by
  have tag := (base.prefixes data).map (fun i => tagCost (d i) (o i) (t i)) (by
    intro z a ctx
    have dur := (base.pull Visit.i ctx).road (root.pull Visit.i ctx) a.snd (metric.pull Visit.i ctx)
    exact a.fst.pair ((clock.pull Visit.i ctx).ratAdd dur).calc)
  exact tag.same (fun _ => via_parts ..)

end OnlineRTSP.Bit
