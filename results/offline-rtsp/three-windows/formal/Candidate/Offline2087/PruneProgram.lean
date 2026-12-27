import Candidate.Offline2087.StateProgram
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [cvx : ∀ i, Indexed (V i)]
    {g : ∀ i, Graph (V i)} {l : ∀ i, Parts (V i)} {a : ∀ i, Side (V i)}
    {q : ∀ i, Growth.State (V i)}

theorem trim (h : Calc n s g) (u : Calc n s a) :
    Calc n s (fun i => Quota.trim (a i) (g i)) := by
  unfold Quota.trim;apply h.filter
  intro y p ctx
  have k := unmask (u.pull Visit.i ctx)
  exact (((k.atArg p.fst).use.or (k.atArg p.snd).use).not)

theorem degree (h : Calc n s g) (u : Calc n s a) :
    Ready n s (fun i => Quota.degree (g i) (a i)) := by
  have h₀ := (h.filter (fun i => Payment.crosses (a i))
    (fun e ctx => crosses (u.pull Visit.i ctx) e)).length.ofNat
  exact h₀.same (fun _ => (degree_integral ..).symm)

theorem dropLeaf (h : Calc n s g) (cs : Calc n s l) :
    Calc n s (fun i => Quota.dropLeaf (l i) (g i)) := by
  have k := cs.find (fun i => leaf (g i)) (by
    intro z c ctx
    have d := degree (h.pull Visit.i ctx) c
    exact d.ratEq (d.const 1))
  let act := fun i (u : Option (Side (V i))) =>
    match u with
    | none => g i
    | some c => Quota.trim c (g i)
  have p := k.option act h (fun t _ _ ctx c => trim (h.pull t ctx) c)
  exact p.same (fun i => by unfold act Quota.dropLeaf stopAt;cases (l i).find? (leaf (g i)) <;> rfl)

theorem prune (h : Calc n s g) (cs : Calc n s l) :
    Calc n s (fun i => Quota.prune (l i) (g i)) :=
  h.asDisplay.num.loop (f:=fun i => Quota.dropLeaf (l i)) h h.bound
    (fun _ _ _ => sub_width (Quota.prune_sub ..))
    (fun t _ _ ctx m => dropLeaf m (cs.pull t ctx))

theorem output (h : Calc n s q) :
    Calc n s (fun i => (q i).read.out) :=
  prune (fields h).snd.fst (fields h).snd.snd.snd

end Offline2087.Program
