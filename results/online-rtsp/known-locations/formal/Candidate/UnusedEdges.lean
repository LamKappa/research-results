import Candidate.ActualSortie
namespace OnlineRTSP.Bit
open Stack Network
variable {U : Type} [DecidableEq U]

theorem depth_left (x : U) (g : Graph U) :
    (repeatN tourStep ([x],g,[]) (2*g.length+1)).2.1=(trace g.length x g).left := by
  let z := trace g.length x g
  have t := depth_run g.length x g (Nat.le_refl _)
  have E : z.calls + 2*z.left.length=2*g.length+1 := t.2.1
  have start := t.2.2 [] []
  rw [List.append_nil] at start
  rw [←E,repeat_add]
  have eq : repeatN tourStep ([x],g,[]) z.calls=([],z.left,x::z.way) := start
  have done (k : Nat) : repeatN tourStep ([],z.left,x::z.way) k=([],z.left,x::z.way) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [repeatN,ih];rfl
  rw [eq,done]

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {a : ∀ i, V i} {fixes need marks : ∀ i, List (V i)}
    {d : ∀ i, Space (V i)} {pending : ∀ i, V i → Bool}
    {rides : ∀ i, List (V i) × List (V i)}

theorem Pool.unusedArcs (pool : Pool n s vs) (start : Calc n s a) (h : Calc n s g) :
    Calc n s (fun i => (trace (g i).length (a i) (g i)).left) := by
  have raw := h.asDisplay.num
  have len : Unary n s (fun i => 2*(g i).length+1) :=
    (Unary.times (u:=fun _ => 2) (h.code.const [(),()]) raw).plus
      (v:=fun _ => 1) (h.code.const [()])
  have z := (((pool.bound.plus (Bounded.const n 1)).times (len.bound.plus
    (Bounded.const _ 1))).plus (Bounded.const _ 1))
  have cost := (z.plus ((h.bound.plus z).plus (Bounded.const _ 1))).plus (Bounded.const _ 1)
  have initial := start.singleton.pair (h.pair
    (show Calc n s (fun i => ([] : List (V i))) from PT.const h.input .tip))
  have result : Calc n s (fun i => repeatN Bit.tourStep ([a i],g i,[]) (2*(g i).length+1)) :=
    len.loop initial cost (fun i _ lim => euler_size (pool.full i) (g i) (a i) lim)
      (fun _ _ _ _ old => old.tourStep)
  exact result.snd.fst.same (fun _ => depth_left ..)

theorem Pool.roundTrips (base : Pool n s pool) (graph : Calc n s g)
    (root : Calc n s a) (road : Calc n s marks) :
    Calc n s (fun i => Excursion.loops (g i) (a i) (marks i)) := by
  have main := base.euler root graph
  have spare := base.unusedArcs root graph
  have bill := (base.moves root (road.append root.singleton)).append spare
  exact (base.euler root bill).pair main

end OnlineRTSP.Bit
