import Candidate.TraceCosts
namespace OnlineRTSP.Bit
open Stack Network Branch

def seqLimit (size len : Nat) := (size+1)*len+1

def traceSize {V : Type} [Codec V] (pool vs : List V) (w : Edge V → Rat) :=
  let N := (Network.complete vs).length
  let A := seqLimit (width pool) vs.length
  let B := seqLimit (2*width pool+1) N
  let P := 8*(OnlineRTSP.width (sumOn (Network.complete vs) w)+2*digits (commonUnit w vs))+7
  seqLimit (A+(B+P+1)+1) N

theorem trail_size {U : Type} [Codec U] [DecidableEq U] {pool vs roots : List U}
    {o : U} {w : Edge U → Rat} {k : Nat} (full : ∀ x, x ∈ pool)
    (loc : roots ⊆ vs) (root : o ∈ roots) (cost : Nonnegative vs w)
    (m : k ≤ (Network.complete vs).length) :
    width (Branch.reduce vs roots o w k).2 ≤ traceSize pool vs w := by
  let tr := (Branch.reduce vs roots o w k).2
  have h := storage loc root cost k
  have small : tr.length ≤ (Network.complete vs).length := Nat.le_trans h.steps m
  let P := 8*(OnlineRTSP.width (sumOn (Network.complete vs) w)+2*digits (commonUnit w vs))+7
  have each (v : Cut U) (j : v ∈ tr) :
      width v ≤ seqLimit (width pool) vs.length+
        (seqLimit (2*width pool+1) (Network.complete vs).length+P+1)+1 := by
    obtain ⟨a,b,c⟩ := h.room v j
    have atMost : width v.1 ≤ seqLimit (width pool) vs.length :=
      Nat.le_trans (width_list (l:=v.1) (fun x _ => width_mem (full x)))
        (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.le_refl _))
    have other : width v.2.1 ≤ seqLimit (2*width pool+1) (Network.complete vs).length :=
      Nat.le_trans (width_list (l:=v.2.1) (fun x _ => edge_width full x))
        (Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.le_refl _))
    change width (v.1,v.2.1,v.2.2) ≤ _
    rw [width_pair,width_pair]
    have enc := (rwidth v.2.2).2
    unfold P
    omega
  exact Nat.le_trans (width_list each) (Nat.add_le_add (Nat.mul_le_mul_left _ small) (Nat.le_refl _))

variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Trail (V i)} {idx : I → Nat}


theorem seq_budget {k l : I → Nat} (a : Bounded n k) (b : Bounded n l) :
    Bounded n (fun i => Bit.seqLimit (k i) (l i)) :=
  ((a.plus (Bounded.const n 1)).times b).plus (Bounded.const n 1)

omit dv fv in
theorem Pool.traceBound (base : Pool n s pool) (data : Calc n s vs) (cost : Apply n s w) :
    Bounded n (fun i => traceSize (pool i) (vs i) (w i)) := by
  have one := Bounded.const n 1
  have two := Bounded.const n 2
  have count := data.graph.asDisplay.num.bound
  have nodes := seq_budget base.bound data.asDisplay.num.bound
  have free := seq_budget ((two.times base.bound).plus one) count
  have price := ((Bounded.const n 8).times ((data.graph.sumOn cost).ratBound.plus (two.times (data.graph.common cost).digits))).plus (Bounded.const n 7)
  exact seq_budget ((nodes.plus ((free.plus price).plus one)).plus one) count

theorem Pool.compute (base : Pool n s pool) (data : Calc n s vs) (r : Calc n s roots)
    (root : Calc n s o) (cost : Apply n s w)
    (loc : ∀ i, roots i ⊆ vs i) (m : ∀ i, o i ∈ roots i) (pos : ∀ i, Nonnegative (vs i) (w i)) :
    Calc n s (fun i => (Branch.compute (vs i) (roots i) (o i) (w i)).2) ∧
    Apply n s (fun i => (Branch.compute (vs i) (roots i) (o i) (w i)).1) := by
  have step : Calc n s (fun i => (Branch.compute (vs i) (roots i) (o i) (w i)).2) := by
    apply data.graph.asDisplay.num.walk (fun i k => (Branch.reduce (vs i) (roots i) (o i) (w i) k).2)
      (PT.const data.input .tip) (base.traceBound data cost)
    · exact fun i _ le => trail_size (base.full i) (loc i) (m i) (pos i) le
    · intro J z p k _ ctx _ old
      have fn := Calc.costAt (k:=k) (vs:=fun j => vs (p j)) (roots:=fun j => roots (p j))
        (o:=fun j => o (p j)) (cost.pull p ctx) (fun _ => loc _) (fun _ => m _) (fun _ => pos _) old
      exact (base.pull p ctx).collectFee
        (state:=fun j => Branch.reduce (vs (p j)) (roots (p j)) (o (p j)) (w (p j)) (k j))
        (data.pull p ctx) (r.pull p ctx) (root.pull p ctx) old fn
  exact ⟨step,Calc.costAt (k:=fun i => (Network.complete (vs i)).length) cost loc m pos step⟩

end OnlineRTSP.Bit
