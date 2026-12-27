import Candidate.Offline2087.SparseLP

namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope OnlineRTSP.Bit OnlineRTSP.Stack
open Program

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {l : ∀ i, List (V i)} {seed : ∀ i, V i} {B : I → Nat}
    {f : ∀ i, Form (V i)} {z : ∀ i, Row (V i)} {P : ∀ i, List (Row (V i))}

omit dv fv in
theorem coin_code (a : Calc n s z) : Ready n s (fun i => coin (z i)) := by
  have fund := a.snd.cons (a.fst.map (fun _ => Prod.snd) (fun t _ => t.snd))
  exact fund.common (f:=fun _ => id) (fun ⦃_ _⦄ _ _ _ t => t)

theorem coeff_code (a : Calc n s f) : Apply n s (fun i => coeff (f i)) := by
  intro J y k v ctx p
  apply Ready.calc
  apply (a.pull k ctx).sumOn (f:=fun j t => if t.1=v j then t.2 else 0)
  intro K w h t q b
  have eq := b.fst.eq (p.pull h q)
  exact (eq.ite b.snd.use (eq.const 0)).calc.same
    (fun _ => by simp only [decide_eq_true_eq])

theorem row_code [∀ i, Indexed (V i)] (pool : Universe n s V) (a : Calc n s z) :
    Calc n s (fun i => encodeRow (z i)) := by
  have u := (coin_code a).ofNat
  refine store (p:=fun i => encodeRow (z i)) pool ?_ (u.ratMul a.snd.use).floor
  intro J y k v ctx p
  have t := coeff_code a.fst k v ctx p
  exact ((u.pull k ctx).ratMul t.use).floor.calc

theorem solveRows_code (pool : Pool n s l) (base : Calc n s seed) (size : Ready n s B)
    (rows : Calc n s P) :
    Calc n s (fun i => solveRows (l i) (seed i) (B i) (P i)) := by
  letI : ∀ i, Indexed (V i) := fun i => ⟨l i,pool.full i⟩
  have hyp : Universe n s V := pool
  have data : Calc n s (fun i => (P i).map encodeRow) :=
    rows.map (fun _ => encodeRow) (fun row ctx => row_code (hyp.pull Visit.i ctx) row)
  exact find_code hyp base size data

theorem ready_point (pool : Pool n s l) (base : Calc n s seed) (size : Ready n s B)
    (rows : Calc n s P) (nd : ∀ i, (l i).Nodup) :
    Calc n s (fun i => solveRows (l i) (seed i) (B i) (P i)) ∧
    ∀ i, match solveRows (l i) (seed i) (B i) (P i) with
         | none => ¬∃ x, ok (l i) (B i) (P i) x
         | some ans => ok (l i) (B i) (P i) (Stored.lookup 0 ans) :=
  by
    refine ⟨solveRows_code pool base size rows,fun i => ?_⟩
    have h := solveRows_spec _ (pool.full i) (nd i) (seed i) (B i) (P i)
    cases e : solveRows (l i) (seed i) (B i) (P i) <;> rw [e] at h <;> exact h

end Offline2087.LP
