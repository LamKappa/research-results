import Candidate.Offline2087.BankCode
import Candidate.Offline2087.SecondRegion
import Candidate.Offline2087.LocalCode

namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program

namespace Code
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [ix : ∀ i, Program.Indexed (V i)]
    {f : ∀ i, Field (C i) (V i)} {S T : ∀ i, Side (V i)} {g h : ∀ i, Routes (C i) (V i)}
    {p : ∀ i, Post (C i) (V i)} {u : ∀ i, C i} {x : ∀ i, V i} {N : I → Nat}
    {R : ∀ i, List (Routes (C i) (V i))} {r : ∀ i, Book (C i) (V i)}
    {P : ∀ i, Query (C i) (V i)} {D : ∀ i, Methods (C i) (V i)}
    {k : ∀ i, StateKey (C i) (V i)} {l : ∀ i, List (Side (V i))}
    {b : ∀ i, Region (C i) (V i)} {v : ∀ i, V i} {q : ∀ i, Post (C i) (V i)}
    {money : I → List Nat} {w : ∀ i, Paint (C i) (V i)} {B : I → Nat}
    {j : ∀ i, C i} {m : ∀ i, Graph (V i)}

theorem primaryF (h : Code n s C V b) (valid : ∀ i, (b i).Setup)
    (count : Ready n s B) (target : Calc n s q) (l : Ready n s money) :
    Calc n s (fun i => (b i).primaryF (B i) (q i) (money i)) := by
  have nil : Calc n s (fun i => ([] : List (Routes (C i) (V i)))) := PT.const h.p.input .tip
  let P := fun i => 0<(b i).volume (money i)
  have k : Ready n s (fun i => decide (P i)) := (l.const 0).ratLt (h.volume l)
  apply Calc.byCase k
  · exact (nil.pre Subtype.val).same (fun i => by
      rw [Region.primaryF,ite_eq_right (of_decide_eq_false i.property)])
  · let J := {i // decide (P i)=true}
    have a := h.cut (fun i => decide (P i)=true)
    have pos (j : J) : P j.val := of_decide_eq_true j.property
    have u := a.input (l.reindex Subtype.val)
    have r := u.recurring (fun j => (valid j.val).ready (pos j)) (count.reindex Subtype.val)
    have t := target.pre (fun j : J => j.val)
    have values : Calc (fun j : J => n j.val) (fun j => s j.val)
        (fun j => (((b j.val).town (money j.val)).recurring (B j.val)).toList.map
          (fun x => (b j.val).finish (q j.val)
            (mapRide (b j.val).project (Stored.lookup [] x)))) := by
      apply r.optionList.map
      intro y x ctx
      have g := a.pull Visit.i ctx
      let logs := fun j : J => (((b j.val).town (money j.val)).recurring (B j.val)).toList
      have empty : Calc (fun j : Visit logs => n j.i.val) y (fun j => ([] : Graph (V j.i.val))) := PT.const x.input .tip
      exact g.finish (t.pull Visit.i ctx) (g.projectR (x.table empty))
    exact values.same (fun j => by rw [Region.primaryF,ite_eq_left (pos j)])

theorem generateF (h : Code n s C V b) (valid : ∀ i, (b i).Setup)
    (count : Unary n s B) (nf : Unary n s N) (K M : Nat) :
    Calc n s (fun i => (b i).generateF K (N i) M (B i)) := by
  have r := ((count.times nf).plus (v:=fun _ => 1) (nf.asList.const [()])).range
  have w := Program.allWords r.calc M
  have menus := Program.allWords h.ctx.tags K
  unfold Region.generateF
  apply menus.flatMap
  intro y x ctx
  have t := h.pull Visit.i ctx
  have c := t.finish x (t.projectR t.coarse)
  apply c.cons
  apply (w.pull Visit.i ctx).flatMap
  intro z v p
  exact (t.pull Visit.i p).primaryF (fun j => valid j.i.i)
    ((count.value.pull Visit.i ctx).pull Visit.i p) (x.pull Visit.i p) v.use
end Code
end Offline2087.Blocks.Region

namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota Island
open scoped Offline2087.Program
namespace Ctx
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [ix : ∀ i, Program.Indexed (V i)]
    {f : ∀ i, Field (C i) (V i)} {S T : ∀ i, Side (V i)} {g h : ∀ i, Routes (C i) (V i)}
    {p : ∀ i, Post (C i) (V i)} {u : ∀ i, C i} {x : ∀ i, V i} {N B : I → Nat}
    {R : ∀ i, List (Routes (C i) (V i))} {r : ∀ i, Book (C i) (V i)}
    {P : ∀ i, Query (C i) (V i)} {D : ∀ i, Methods (C i) (V i)}
    {k : ∀ i, StateKey (C i) (V i)} {l : ∀ i, List (Side (V i))}

set_option maxHeartbeats 550000 in
theorem localRowsF (h : Ctx n s C V f) (good : ∀ i, Regular (f i))
    (count : Unary n s B) (nf : Unary n s N) (M K : Nat) :
    Apply n s (fun i => Blocks.localRowsF (f i) (N i) M (B i) K) := by
  intro J y k t ctx v
  have c := h.pull k ctx
  let words := fun j => Quota.choices (permitted (f (k j)) (t j)) K
  have inputs : Calc (fun j => n (k j)) y words :=
    Program.allWords (c.tags.filter (fun j e => t j e.2)
      (fun e p => (((Program.unmask v).pull Visit.i p).atArg e.snd).use)) _
  unfold Blocks.localRowsF
  apply inputs.flatMap
  intro z p u
  apply p.flatMap
  intro a e b
  let W := fun j : Visit words => j.a
  let x := fun (j : Visit W) => Region.mk (f (k j.i.i)) (t j.i.i) j.i.a j.a
  have m : Region.Code (fun j : Visit W => n (k j.i.i)) a
      (fun j => C (k j.i.i)) (fun j => V (k j.i.i)) x :=
    ⟨(c.pull Visit.i u).pull Visit.i b,(v.pull Visit.i u).pull Visit.i b,p.pull Visit.i b,e⟩
  have ok (j : Visit W) : (x j).Setup := by
    have l : j.i.a ∈ words j.i.i := j.i.mem
    have subset := (choices_iff.mp l).1
    exact ⟨good _,fun _ v => (List.mem_filter.mp (subset v)).2,j.mem⟩
  exact m.generateF (B:=fun j : Visit W => B (k j.i.i)) (N:=fun j : Visit W => N (k j.i.i)) ok
    (((count.asList.pull k ctx).pull Visit.i u).pull Visit.i b)
    (((nf.asList.pull k ctx).pull Visit.i u).pull Visit.i b) K M

theorem uniformF (h : Ctx n s C V f) (good : ∀ i, Regular (f i))
    (nf : Unary n s N) (count : Unary n s B) (M K : Nat) :
    Apply n s (fun i => Blocks.secondRows (f i) (N i) M (B i) K) :=
  h.rounds (D:=fun i => Blocks.localRowsF (f i) (N i) M (B i)) good nf M
    (h.localRowsF good count nf M) Blocks.rounds K

end Ctx
end Offline2087.Blocks

