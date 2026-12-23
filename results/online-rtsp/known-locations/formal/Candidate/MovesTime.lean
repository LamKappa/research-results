import Candidate.ScoringTime
namespace OnlineRTSP.Bit
open Stack Network Geo
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs l roots : ∀ i, List (V i)}
    {a b : ∀ i, V i} {e : ∀ i, Edge (V i)}
    {d : ∀ i, Space (V i)} {w : ∀ i, Edge (V i) → Rat} {g : ∀ i, Graph (V i)}


omit dv fv in
theorem Pool.moves (h : Pool n s vs) (v : Calc n s a) (t : Calc n s l) :
    Calc n s (fun i => Network.moves (a i) (l i)) := by
  let F := fun i (z : List (V i)) => (endpoint (a i) z,Network.moves (a i) z)
  have inner := ((((Bounded.const _ 2).times h.bound).plus (Bounded.const _ 2)).times
    t.asDisplay.num.bound).plus (Bounded.const _ 1)
  have cap := (h.bound.plus inner).plus (Bounded.const _ 1)
  have run : Calc n s (fun i => F i (l i)) := by
    have empty : Calc n s (fun i => ([] : Graph (V i))) := PT.const t.input .tip
    apply t.scan F (v.pair empty)
    · apply (cap.reindex Visit.i).le
      intro j;unfold F;rw [width_pair]
      have b := width_list (l:=Network.moves (a j.i) j.prev) (fun e _ => edge_width (h.full j.i) e)
      rw [moves_length] at b
      exact Nat.add_le_add (Nat.add_le_add (width_mem (h.full _ _))
        (Nat.le_trans b (Nat.add_le_add (Nat.mul_le_mul_left _ j.steps) (Nat.le_refl _)))) (Nat.le_refl _)
    · intro z x old _
      exact (x.pair (old.snd.append (old.fst.pair x).singleton)).same (fun j => by
        simp [F,moves_join,endpoint_join,endpoint,Network.moves])
  exact run.snd

omit dv fv in
theorem Pool.road (h : Pool n s vs) (v : Calc n s a) (t : Calc n s l)
    (metric : Apply n s (fun i => fare (d i))) :
    Ready n s (fun i => Network.length (d i) (a i) (l i)) :=
  (h.moves v t).sumOn metric

omit dv fv in
theorem Pool.via (h : Pool n s vs) (u : Calc n s a) (v : Calc n s b) (t : Calc n s l)
    (metric : Apply n s (fun i => fare (d i))) :
    Ready n s (fun i => Network.via (d i) (a i) (b i) (l i)) :=
  h.road u (t.append v.singleton) metric

theorem Pool.twice (h : Pool n s vs) (v : Calc n s a) (t : Calc n s l)
    (metric : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => Network.twice (l i) (a i) (fare (d i))) := by
  have tree := h.spanning t v metric
  exact h.euler v (tree.append tree)

theorem Pool.plan (h : Pool n s vs) (v : Calc n s a)
    (metric : Apply n s (fun i => fare (d i))) :
    Calc n s (fun i => edgePlan (d i) (vs i) (a i)) :=
  h.moves v (h.twice v h.data metric)

theorem Pool.dyadic (h : Pool n s vs) (v : Calc n s a)
    (metric : Apply n s (fun i => fare (d i))) (k : Nat) :
    Calc n s (fun i => duo (Geo.seeds (d i) (vs i) (sparseFactor k))
      (choosePair (d i) (vs i) (a i) k)) :=
  (ground_seed h metric (v.code.const (sparseFactor k))).winner (h.plan v metric) k

end OnlineRTSP.Bit
