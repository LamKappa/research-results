import StaticCore.EulerTime
namespace OnlineRTSP.Bit
open Stack Network

variable {U : Type} [DecidableEq U]
def outstanding (t : List U) : List U → List U
  | [] => t
  | x::l => if x ∈ t then outstanding (t.erase x) l else outstanding t l

theorem unfinished (t l : List U) : (outstanding t l).Sublist t := by
  induction l generalizing t with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    rw [outstanding]
    split
    · exact (ih _).trans List.erase_sublist
    · exact ih _

theorem keptList (t l : List U) : (recordFirst t l).Sublist l := by
  induction l generalizing t with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    rw [recordFirst]
    split
    · exact .cons_cons a (ih _)
    · exact .cons a (ih _)

theorem advance_target (t l : List U) (x : U) :
    outstanding t (l++[x])=if x ∈ outstanding t l then (outstanding t l).erase x else outstanding t l := by
  induction l generalizing t with
  | nil => rw [List.nil_append,outstanding];rfl
  | cons a l ih =>
    rw [List.cons_append,outstanding,outstanding]
    split <;> exact ih _

theorem advance_order (t l : List U) (x : U) :
    recordFirst t (l++[x])=if x ∈ outstanding t l then recordFirst t l++[x] else recordFirst t l := by
  induction l generalizing t with
  | nil => simp only [List.nil_append,recordFirst,outstanding];rfl
  | cons a l ih =>
    rw [List.cons_append,recordFirst,recordFirst,outstanding]
    split
    · rw [ih];split <;> rfl
    · exact ih _
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs l roots : ∀ i, List (V i)}
    {a b : ∀ i, V i} {e : ∀ i, Edge (V i)}
    {d : ∀ i, Space (V i)} {w : ∀ i, Edge (V i) → Rat} {g : ∀ i, Graph (V i)}

theorem Calc.record (targets : Calc n s vs) (route : Calc n s l) :
    Calc n s (fun i => recordFirst (vs i) (l i)) := by
  let F := fun i (v : List (V i)) => (outstanding (vs i) v,recordFirst (vs i) v)
  have start : Calc n s (fun i => F i []) :=
    targets.pair (PT.const targets.input .tip)
  have bound := (targets.bound.plus route.bound).plus (Bounded.const _ 1)
  have run : Calc n s (fun i => F i (l i)) := by
    apply route.scan F start
    · apply (bound.reindex Visit.i).le
      intro j;unfold F
      rw [width_pair]
      have sub : j.prev.Sublist (l j.i) := by rw [j.eq];exact List.sublist_append_left ..
      exact Nat.add_le_add (Nat.add_le_add (sub_width (unfinished ..))
        (sub_width ((keptList ..).trans sub))) (Nat.le_refl _)
    · intro z x old _
      have step := (old.fst.erase x).pair (old.snd.append x.singleton)
      apply (Calc.ifThen (x.member old.fst) step old).same
      intro j
      simp only [F,advance_order,advance_target,decide_eq_true_eq]
      split <;> rfl
  exact run.snd

theorem Pool.staticTrip (pool : Pool n s vs) (vertices : Calc n s l)
    (root : Calc n s a) (metric : Apply n s (fun i => Network.fare (d i))) :
    Calc n s (fun i => christofides (vs i) (l i) (a i) (d i)) := by
  have tree := pool.spanning vertices root metric
  have pairing := pool.repair vertices root metric tree
  exact (vertices.erase root).record (pool.euler root (tree.append pairing))

theorem Pool.travel (pool : Pool n s vs) (vertices : Calc n s l)
    (root : Calc n s a) (metric : Apply n s (fun i => Network.fare (d i))) :
    Calc n s (fun i => Stored.travel (vs i) (l i) (a i) (d i)) :=
  (pool.staticTrip vertices root metric).same (fun i => (Stored.travel_eq _ (pool.full i) _ _ _).symm)

end OnlineRTSP.Bit
