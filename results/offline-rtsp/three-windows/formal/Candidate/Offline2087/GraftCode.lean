import Candidate.Offline2087.FillProgram
import Candidate.Offline2087.Undo
import Candidate.Offline2087.SweepCode

namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit
open Quota (Side)

theorem depth {V : Type} [DecidableEq V] (r : Side V) (es : Graph V) (k : Nat) :
    (repeatN (next r es) [] k).length ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [repeatN,next];split
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {A : I → Type} [ca : ∀ i, Codec (A i)]
    {B : ∀ i, Roots (A i) (V i)}
    {vs : ∀ i, List (V i)} {l : ∀ i, Rows (A i) (V i)}
    {g : ∀ i, Graph (V i)} {z : ∀ i, Cap (V i)}
    {p o : ∀ i, V i} {r : ∀ i, V i → Rat}
    {D : I → Nat} {e : ∀ i, Edge (V i)} {b : I → Rat}
    {active : ∀ i, Side (V i)}

abbrev RootProgram (n : I → Nat) (s : I → Expr) (A V : I → Type)
    [∀ i, Codec (A i)] [∀ i, Codec (V i)] (B : ∀ i, Roots (A i) (V i)) :=
  Apply n s (fun i (p : A i × V i) => B i p.1 p.2)

omit dv fv in
theorem rootAt {u : ∀ i, A i} (h : RootProgram n s A V B) (t : Calc n s u) :
    Apply n s (fun i => B i (u i)) :=
  fun ⦃_ _⦄ k _ ctx v => (h.pull k ctx).atArg ((t.pull k ctx).pair v)

theorem reached_code (base : Apply n s active) (a : Calc n s g) (v : Calc n s p) :
    Ready n s (fun i => reached (active i) (g i) (p i)) := by
  have f := a.any (fun i e => decide (e.2=p i))
    (fun t u => t.snd.eq (v.pull Visit.i u))
  exact ((base.atArg v).use.or f)

theorem next_code {es : ∀ i, Graph (V i)}
    (base : Apply n s active) (edges : Calc n s es) (a : Calc n s g) :
    Calc n s (fun i => next (active i) (es i) (g i)) := by
  have hit := edges.find (fun i => plugs (active i) (g i)) (by
    intro t e u
    have start := base.pull Visit.i u
    have k := a.pull Visit.i u
    exact (reached_code start k e.fst).and (reached_code start k e.snd).not)
  let action := fun i (p : Option (Edge (V i))) => match p with
    | none => g i
    | some y => y::g i
  have b := hit.option action a (fun p _ _ ctx e => e.cons (a.pull p ctx))
  exact b.same (fun i => by unfold action next;cases (es i).find? (plugs (active i) (g i)) <;> rfl)

theorem graft_code (pool : Pool n s vs) (base : Apply n s active) (edges : Calc n s g) :
    Calc n s (fun i => graft (active i) (g i)) := by
  have t := edges.asDisplay.num
  have b := (((pool.graph.bound.plus (Bounded.const n 1)).times t.bound).plus (Bounded.const n 1))
  have nil : Calc n s (fun i => ([] : Graph (V i))) := PT.const edges.input .tip
  apply t.loop (f:=fun i => next (active i) (g i)) nil b
  · intro i k u
    have h := Nat.le_trans (depth (active i) (g i) k) u
    exact Nat.le_trans (width_list (fun e _ => width_mem (pool.graph.full i e)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.le_refl _))
  · intro J y k _ _ ctx old
    exact next_code (base.pull k ctx) (edges.pull k ctx) old

theorem reroute_code (v : Calc n s p) (w : Calc n s e) (h : Calc n s g) :
    Calc n s (fun i => reroute (p i) (e i) (g i)) := by
  have t := h.filter (fun i u => decide (u≠e i))
    (fun b c => (b.eq (w.pull Visit.i c)).not.same (fun _ => by simp))
  exact (w.fst.pair v).cons ((v.pair w.snd).cons t)

theorem has_code (w : Calc n s e) :
    Apply n s (fun i => Split.has (A:=A i) (e i)) :=
  fun ⦃_ _⦄ k _ ctx v => ((w.pull k ctx).member v.snd).calc

theorem hit_code (h : RootProgram n s A V B) (w : Calc n s p) :
    Apply n s (fun i => hits (B i) (p i)) := by
  intro J y k x ctx v
  have t := rootAt (B:=fun j => B (k j)) (h.pull k ctx) v.fst
  exact (reached_code t v.snd (w.pull k ctx)).calc

theorem replace_code (pool : Pool n s vs) (h : RootProgram n s A V B)
    (v : Calc n s p) (w : Calc n s e) : Apply n s (fun i => replace (B i) (p i) (e i)) := by
  intro J y k x ctx c
  have t := rootAt (B:=fun j => B (k j)) (h.pull k ctx) c.fst
  have p := reroute_code (v.pull k ctx) (w.pull k ctx) c.snd
  exact c.fst.pair (graft_code (pool.pull k ctx) t p)
end Offline2087.Split
