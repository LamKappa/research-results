import Candidate.Offline2087.BookCode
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
    {p : ∀ i, Post (C i) (V i)} {u : ∀ i, C i} {x : ∀ i, V i} {N : I → Nat}
    {R : ∀ i, List (Routes (C i) (V i))} {r : ∀ i, Book (C i) (V i)}
    {P : ∀ i, Query (C i) (V i)} {D : ∀ i, Methods (C i) (V i)}
    {k : ∀ i, StateKey (C i) (V i)} {l : ∀ i, List (Side (V i))}


omit fc in
theorem repeatRows {M : Nat}
    {W : ∀ i, Option (Methods (C i) (V i))}
    (h : Ctx n s C V f)
    (generate : ∀ K, Apply n s (fun i => Blocks.layer (f i) (N i) M (D i) (W i) K)) :
    ∀ K, Apply n s (fun i => wave (f i) (N i) M (D i) (W i) K) := by
  have nil : Calc n s (fun i => ([] : Routes (C i) (V i))) := PT.const h.points.data.input .tip
  intro K
  induction K with
  | zero => exact nil.singleton.constant
  | succ K ih =>
    intro J y k t ctx v
    have a := ((generate (K+1)).pull k ctx).atArg v
    have b := (h.pull k ctx).zero (K+1) v (ih.pull k ctx)
    exact (nil.pull k ctx).cons (a.append b)

theorem rounds (h : Ctx n s C V f) (good : ∀ i, Regular (f i)) (nf : Unary n s N)
    (M : Nat) (generate : ∀ K, Apply n s (fun i => D i K)) (m : Nat) :
    ∀ K, Apply n s (fun i => improve (f i) (N i) M (D i) m K) := by
  induction m with
  | zero =>
    apply h.repeatRows (W:=fun _ => none) (M:=M) (D:=D) (N:=N)
    intro K J y k v ctx t
    exact (((generate K).pull k ctx).atArg t).same (fun j => by
      simp only [Blocks.layer,List.append_nil])
  | succ m ih =>
    apply h.repeatRows (W:=fun i => some (improve (f i) (N i) M (D i) m)) (M:=M) (D:=D) (N:=N)
    intro K J y k v ctx t
    have a := ((generate K).pull k ctx).atArg t
    have old := (ih (childPorts K)).pull k ctx
    have next := (h.pull k ctx).collect (N:=fun j => N (k j)) (fun _ => good _)
      (nf.asList.pull k ctx) M K old t
    exact a.append next

end Ctx
end Offline2087.Blocks
