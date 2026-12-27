import Candidate.Offline2087.RowRange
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

omit cv dv fv ca in
theorem row_poly {w g m v : I → Nat} (x : Bounded n w) (p : Bounded n g)
    (q : Bounded n m) (k : Bounded n v) (d : Bounded n (fun i => digits (D i))) :
    Bounded n (fun i => rowCap (w i) (g i) (m i) (v i) (digits (D i))) := by
  have b := ((p.plus (Bounded.const n 1)).times k).plus (Bounded.const n 1)
  exact tablePoly ((x.plus b).plus (Bounded.const n 1)) q d

theorem available_code (h : RootProgram n s A V B) (start : Calc n s p)
    {v : ∀ i, V i} (u : Calc n s v) :
    Apply n s (fun i => fits (B i) (p i) (v i)) := by
  intro J y k x ctx t
  have a := hit_code h start k x ctx t
  have b := hit_code h u k x ctx t
  exact (b.use.and a.use.not).calc

theorem room_code (c : Apply n s z) (h : RootProgram n s A V B) (cap : Ready n s b)
    (start : Calc n s p) {v : ∀ i, V i} (u : Calc n s v) (data : Calc n s l) :
    Ready n s (fun i => room (B i) (b i) (z i) (p i) (v i) (l i)) := by
  have e := u.pair start
  have use := mass_code data (has_code e)
  have reached := mass_code data (hit_code h start)
  exact ((c.atArg e).use.ratSub use).ratMin ((cap.const 0).ratMax (cap.ratSub reached))

omit dv fv in
theorem attach_code (start : Calc n s p) {v : ∀ i, V i} (u : Calc n s v) :
    Apply n s (fun i => attach (A:=A i) (p i) (v i)) :=
  fun ⦃_ _⦄ k _ ctx a => a.fst.pair (((u.pair start).pull k ctx).cons a.snd)

theorem apply_program {x : ∀ i, List (Edge (V i) × Rat)}
    (pool : Pool n s vs) (h : RootProgram n s A V B)
    (atP : Calc n s p) (data : Calc n s l) (steps : Calc n s x)
    (dn : ∀ i, 0 < D i) (dp : Bounded n (fun i => digits (D i)))
    (start : ∀ i, Kept (B i) (l i) (D i) (l i))
    (tokens : ∀ i, ∀ e ∈ x i, IntegralAt (D i) e.2) :
    Calc n s (fun i => applyEdits (B i) (p i) (l i) (x i)) := by
  let F := fun i => applyEdits (B i) (p i) (l i)
  have bound := row_poly data.bound pool.graph.bound
    (data.asDisplay.num.bound.plus steps.asDisplay.num.bound) pool.unary.bound dp
  have k (j : Visit x) : Kept (B j.i) (l j.i) (D j.i) (F j.i j.prev) :=
    (start j.i).edited _ j.prev (fun e m => tokens _ e (by rw [j.eq];exact List.mem_append_left _ m))
  apply steps.scan F data
  · apply (bound.reindex Visit.i).le
    intro j
    exact (k j).bound (dn _) (pool.full _)
      (Nat.le_trans (edits_length ..) (Nat.add_le_add (Nat.le_refl _) j.steps))
  · intro y v old ctx
    have use := replace_code (pool.pull Visit.i ctx) (B:=fun j : Visit x => B j.i)
      (h.pull Visit.i ctx) (atP.pull Visit.i ctx) v.fst
    have a := fill_code old (has_code v.fst) use v.snd.use
      (D:=fun j => D j.i) (fun _ => dn _) (dp.reindex Visit.i)
      (fun j => tokens j.i _ j.mem) (fun j => (k j).live) (fun j => (k j).ticks)
    exact a.same (fun j => by
      simp only [F,applyEdits,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl)

theorem leaf_program (pool : Pool n s vs) (h : RootProgram n s A V B)
    (c : Apply n s z) (t : Ready n s b) (atP : Calc n s p) (data : Calc n s l)
    (dn : ∀ i, 0 < D i) (dp : Bounded n (fun i => digits (D i)))
    (start : ∀ i, Kept (B i) (l i) (D i) (l i))
    (f : ∀ i, lattice (D i) (z i)) (q : ∀ i, IntegralAt (D i) (b i)) :
    Calc n s (fun i => leaves (B i) (b i) (z i) (p i) (l i) (vs i)) := by
  let F := fun i => leaves (B i) (b i) (z i) (p i) (l i)
  have bound := row_poly data.bound pool.graph.bound
    (data.asDisplay.num.bound.plus pool.unary.bound) pool.unary.bound dp
  have k (j : Visit vs) : Kept (B j.i) (l j.i) (D j.i) (F j.i j.prev) :=
    (start j.i).leaves _ j.prev (f _) (q _)
  apply pool.data.scan F data
  · apply (bound.reindex Visit.i).le
    intro j
    exact (k j).bound (dn _) (pool.full _)
      (Nat.le_trans (leaves_length ..) (Nat.add_le_add (Nat.le_refl _) j.steps))
  · intro y v old ctx
    have base : RootProgram (fun j : Visit vs => n j.i) y (fun j => A j.i)
        (fun j => V j.i) (fun j => B j.i) := h.pull Visit.i ctx
    have node := atP.pull Visit.i ctx
    have price := room_code (c.pull Visit.i ctx) base (t.pull Visit.i ctx) node v old
    have a := fill_code old (available_code base node v)
      (attach_code (A:=fun j : Visit vs => A j.i) node v) price
      (D:=fun j => D j.i) (fun _ => dn _) (dp.reindex Visit.i)
      (fun j => room_grid _ _ _ (k j).ticks (f _) (q _))
      (fun j => (k j).live) (fun j => (k j).ticks)
    exact a.same (fun j => by
      simp only [F,leaves,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl)

end Offline2087.Split
