import Candidate.Offline2087.HistoryProgram
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit
open Distribution

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {A : I → Type} [ca : ∀ i, Codec (A i)]
    {B : ∀ i, Roots (A i) (V i)}
    {vs : ∀ i, List (V i)} {l : ∀ i, Rows (A i) (V i)}
    {g : ∀ i, Graph (V i)} {z : ∀ i, Cap (V i)}
    {p o : ∀ i, V i} {r : ∀ i, V i → Rat}
    {D : I → Nat} {e : ∀ i, Edge (V i)} {b : I → Rat}
    {nodes : ∀ i, List (V i)} {base : ∀ i, Distribution.Table (A i)}
    {target : ∀ i, V i → Rat}

theorem restore_program (pool : Pool n s vs) (origin : Calc n s o) (root : RootProgram n s A V B)
    (cap : Apply n s z) (rates : Apply n s r) (v : Calc n s p) (limit : Ready n s b)
    (data : Calc n s l)
    (valid : ∀ i, Valid (vs i) (o i) (z i) (r i))
    (dn : ∀ i, 0<D i) (dp : Bounded n (fun i => digits (D i)))
    (f : ∀ i, lattice (D i) (z i)) (a : ∀ i x, IntegralAt (D i) (r i x))
    (c : ∀ i, IntegralAt (D i) (b i)) (ticks : ∀ i, fine (D i) (l i))
    (good : ∀ i, RowsOK (B i) (eliminate (vs i) (o i) (r i) (p i) (z i)) (l i)) :
    Calc n s (fun i => restore (vs i) (o i) (B i) (r i) (p i) (z i) (l i) (b i)) := by
  have t := record_program pool origin cap rates v valid dn dp f a
  let X := fun i => edits (vs i) (o i) (r i) (p i) (z i) (Network.complete (vs i))
  have steps : Calc n s X := t.snd.same (fun _ => by rw [recordCode,report_spec])
  have integral (i) (e) (m : e ∈ X i) : IntegralAt (D i) e.2 :=
    (edit_width (valid i) (f i) (a i) (p i) _ e m).1
  have temp := apply_program pool root v data steps dn dp
    (fun i => (good i).kept (ticks i)) integral
  refine leaf_program pool root cap limit v temp dn dp ?_ f c
  intro i
  have h := (undo_spec (valid i) (p i) (Network.complete (vs i)) (good i)).1
  exact h.kept (applyEdits_fine _ _ (ticks i) _ (integral i))

omit dv fv in
theorem seed_code (h : Calc n s base) : Calc n s (fun i => seed (V:=V i) (base i)) := by
  have none : Calc n s (fun i => ([] : Graph (V i))) := PT.const h.input .tip
  apply h.map (fun _ a => ((a.1,[]),a.2))
  intro y x ctx
  exact (x.fst.pair (none.pull Visit.i ctx)).pair x.snd

theorem build_program (pool : Pool n s vs) (origin : Calc n s o)
    (root : RootProgram n s A V B) (data : Calc n s base)
    (fees : Apply n s target) (rates : Apply n s r) (cap : Apply n s z)
    (ord : Calc n s nodes)
    (a : ∀ i, Request (vs i) (o i) (B i) (base i) (target i) (r i) (z i) (nodes i))
    (dn : ∀ i, 0<D i) (dp : Bounded n (fun i => digits (D i)))
    (f : ∀ i, lattice (D i) (z i)) (ra : ∀ i x, IntegralAt (D i) (r i x))
    (c : ∀ i x, IntegralAt (D i) (target i x)) (ticks : ∀ i, fine (D i) (base i)) :
    Calc n s (fun i => build (vs i) (o i) (B i) (base i) (target i) (r i) (z i) (nodes i)) := by
  let S := fun i => stage (vs i) (o i) (B i) (base i) (target i) (r i) (z i) (nodes i)
  have start := seed_code (V:=V) data
  have count := data.asDisplay.num.bound.plus (ord.asDisplay.num.bound.times
    (pool.graph.unary.bound.plus pool.unary.bound))
  have bound := row_poly start.bound pool.graph.bound count pool.unary.bound dp
  have run : Calc n s (fun i => S i (nodes i).length) := by
    apply ord.asDisplay.num.walk S (start.same (fun _ => (stage_start ..).symm)) bound
    · intro i k m
      let x := interim (vs i) (o i) (r i) (z i) (nodes i) k
      let l := (nodes i).drop ((nodes i).length-k)
      obtain ⟨ok,g,_⟩ := build_ok (partial_ok (a i) k)
      have h : Kept (B i) (seed (base i)) (D i) (S i k) :=
        ⟨ok.norm,stage_small (a i) (ticks _) (f _) (ra _) (c _) k,g.lineage,ok.rooted⟩
      have length := build_length (vs i) (o i) (B i) (base i) (target i) x.1 x.2 l
      apply h.bound (dn _) (pool.full i)
      apply Nat.le_trans length
      exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _
        (show l.length ≤ (nodes i).length by unfold l;rw [List.length_drop];omega))
    · intro J y t k h ctx idx prev
      let j := fun a => (nodes (t a)).length-(k a+1)
      have atJ (u) : j u < (nodes (t u)).length := by unfold j;have := h u;omega
      let pin := fun a => (nodes (t a))[j a]'(atJ a)
      let q := fun a => (nodes (t a)).take (j a)
      let net := fun a => history (vs (t a)) (o (t a)) (r (t a)) (z (t a)) (q a)
      have pos : Ready (fun x => n (t x)) y j :=
        (ord.length.pull t ctx).sub (idx.add (idx.const 1))
      have direct : Calc (fun x => n (t x)) y pin := by
        apply Calc.unwrap
        exact ((ord.pull t ctx).index pos).same
          (fun u => List.getElem?_eq_getElem (atJ u))
      have prefixCode := Program.take (ord.pull t ctx) pos
      have mx := pool.pull t ctx
      have g := forward_code mx (origin.pull t ctx) (cap.pull t ctx) (rates.pull t ctx)
        prefixCode (fun j => (a _).live) (fun j => dn (t j)) (dp.reindex t)
        (fun _ => f _) (fun _ => ra _)
      have travel := mx.graph.lookup (f:=fun j => (net j).2) g.snd (ctx.const (0:Rat)).calc
      have active := mx.lookup (f:=fun j => (net j).1) g.fst (ctx.const (0:Rat)).calc
      have prop (j : J) := forward (a (t j)).live (f _) (ra _) (q j)
      have valid (u : J) : RowsOK (B (t u))
          (eliminate (vs (t u)) (o (t u)) (absentRate (pin u) (net u).1) (pin u) (net u).2)
          (S (t u) (k u)) := by
        have cur := (build_ok (partial_ok (a (t u)) (k u))).1
        have same : interim (vs (t u)) (o (t u)) (r (t u)) (z (t u)) (nodes (t u)) (k u) =
            chargeOff (vs (t u)) (o (t u)) (net u) (pin u) := by
          unfold interim net q history pin
          rw [show (nodes (t u)).length-k u = j u+1 by unfold j;have := h u;omega,
            List.take_succ_eq_append_getElem (atJ u),List.foldl_append,List.foldl_cons,List.foldl_nil]
        change RowsOK _ _ (S (t u) (k u)) at cur
        rw [same] at cur
        exact cur
      have val := restore_program (B:=fun j => B (t j)) mx (origin.pull t ctx)
        (root.pull t ctx) travel (rate_code active direct) direct ((fees.pull t ctx).atArg direct).use
        prev (fun j => free (prop j).1 _) (fun j => dn (t j)) (dp.reindex t)
        (fun j => (prop j).2.1) (fun j => rate_integral (prop j).2.2.1 _)
        (fun _ => c _ _) (fun j => stage_small (a _) (ticks _) (f _) (ra _) (c _) (k j)) valid
      exact val.same (fun u => (stage_succ _ _ _ _ _ _ _ _ (h u)).symm)
  exact run.same (fun _ => stage_end ..)
end Offline2087.Split
