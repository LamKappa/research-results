import Candidate.OneLayer
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable {a b l : List V}

variable {hi : List V} {F : Family V}


structure Request (vs roots late hi : List V) (o : V) : Prop where
  first : roots ⊆ vs
  eligible : late ⊆ roots
  selected : late ⊆ hi
  scope : hi ⊆ vs
  root : o ∈ late

structure Delivered (vs roots late hi : List V) (g : Graph V) : Prop where
  inside : Local vs g
  first : Delivers g roots vs
  second : Delivers g late hi

theorem Delivered.components (b : Delivered vs roots late hi g) :
    Covers vs roots g ∧ Covers hi late g := ⟨b.first.covers,b.second.covers⟩

variable [DecidableEq V]

def second (vs late hi : List V) (o : V) (w : Edge V → Rat) :=
  revertLinks vs w (layer hi late o (spanCost vs w))

theorem second_legal (q : Request vs roots late hi o) (cost : Nonnegative vs w) :
    Local vs (second vs late hi o w) ∧ Delivers (second vs late hi o w) late hi := by
  have ⟨loc,ok,_⟩ := optimal_layer q.selected q.root (nonneg_links cost q.scope)
  exact ⟨realizable_links w loc q.scope,connect_links w loc q.scope ok⟩

theorem second_fee (nd : vs.Nodup) (q : Request vs roots late hi o) (cost : Nonnegative vs w)
    (f : Reference vs roots late hi F) :
    sumOn (second vs late hi o w) w ≤ sumOn (carried F) w := by
  rw [second,links_bill]
  have h := (optimal_layer q.selected q.root (nonneg_links cost q.scope)).2.2.2
  exact Rat.le_trans (h _ (later_in q.selected F).local_edges f.strong.later.delivers)
    (trim_cost nd cost f.loc late hi)

def both (vs roots late hi : List V) (o : V) (w : Edge V → Rat) :=
  let p := compute vs roots o w
  liftBack vs roots late p.2 (freeArcs vs p.1 ++ second vs late hi o p.1)

theorem two_levels (nd : vs.Nodup) (q : Request vs roots late hi o) (cost : Nonnegative vs w) :
    let H := both vs roots late hi o w
    Delivered vs roots late hi H ∧ ∀ F, Reference vs roots late hi F →
      sumOn H w ≤ sumOn (carried F) w := by
  let p := compute vs roots o w
  let G := second vs late hi o p.1
  let S := freeArcs vs p.1 ++ G
  have ⟨c,r⟩ := computed q.first (q.eligible q.root) cost
  have ⟨loc,cov⟩ := second_legal q c.sign
  have ⟨inside,price,a,b⟩ := c.refund late S q.eligible (local_union (free_local _ _) loc)
  refine ⟨⟨inside,?_,?_⟩,?_⟩
  · exact fun x m => a _ ((r x m).more (fun _ k => k) (fun _ k => List.mem_append_left _ k))
  · exact fun x m => b _ ((cov x m).more (fun _ k => k) (fun _ k => List.mem_append_right _ k))
  · intro F f
    refine Rat.le_trans price (Rat.le_trans ?_ (c.paid _ f.full.delivers))
    unfold S;rw [sum_append,free_cost,Rat.zero_add]
    exact Rat.add_le_add_right.mpr (second_fee nd q c.sign f)

end OnlineRTSP.Branch
