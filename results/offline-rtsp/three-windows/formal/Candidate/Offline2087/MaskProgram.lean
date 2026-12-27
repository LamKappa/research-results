import Candidate.Offline2087.RunWidth
import Candidate.Offline2087.CollectProgram

/-! Private encodings. A Boolean membership function is stored by its
true positions in the enumerated pool. A state machine stores the full
list of growth lots, not the segmentation used only by the proof. -/
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota

class Indexed (A : Type) where
  list : List A
  full : ∀ x, x ∈ list
def universeOf (V : Type) [Indexed V] : List V := Indexed.list
section
variable {V : Type} [Indexed V] [Codec V]
scoped instance sideCode : Codec (V → Bool) :=
  ⟨fun t => encode ((universeOf V).filter t)⟩
scoped instance lotCode : Codec (Lot V) := ⟨fun u => encode (u.side,u.amount)⟩
scoped instance stateCode : Codec (Growth.State V) :=
  ⟨fun u => encode (u.groups,u.bought,u.dual,u.asleep)⟩
theorem side_bound (c : Side V) : Bit.width c ≤ Bit.width (universeOf V) :=
  sub_width (show ((universeOf V).filter c).Sublist (universeOf V) from List.filter_sublist)
end

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    [cvx : ∀ i, Indexed (V i)]
    {C D : ∀ i, Side (V i)} {X : ∀ i, V i} {l : ∀ i, List (V i)}
    {cs : ∀ i, Parts (V i)} {e : ∀ i, Edge (V i)}

abbrev Universe (n : I → Nat) (s : I → Expr) (V : I → Type)
    [∀ i, Codec (V i)] [∀ i, Indexed (V i)] := Pool n s (fun i => universeOf (V i))

omit dv fv in
theorem mask (pool : Universe n s V) (h : Apply n s C) : Calc n s C :=
  pool.data.masked h

theorem unmask (h : Calc n s C) : Apply n s C := by
  have view : Calc n s (fun i => (universeOf (V i)).filter (C i)) := h
  intro J z p x ctx a
  have b := a.member (view.pull p ctx)
  exact (b.same (a':=fun j => C (p j) (x j)) (fun j => by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,List.mem_filter]
    exact ⟨And.right,fun t => ⟨Indexed.full _,t⟩⟩)).calc

theorem inside (pool : Calc n s l) (x : Calc n s C) (y : Calc n s D) :
    Ready n s (fun i => Quota.inside (l i) (C i) (D i)) := by
  have test := pool.any (fun i v => (C i v && !(D i v))) (fun a ctx =>
    ((unmask x Visit.i (fun j => j.a) ctx a).use.and
      (unmask y Visit.i (fun j => j.a) ctx a).use.not))
  apply test.not.same
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [inside_iff]
  have neg (v : Bool) : (!v)=true ↔ v=false := by cases v <;> decide
  simp only [neg,List.any_eq_false,Bool.and_eq_true]
  grind

theorem crosses (h : Calc n s C) (u : Calc n s e) :
    Ready n s (fun i => Payment.crosses (C i) (e i)) :=
  ((unmask h).atArg u.fst).use.xor ((unmask h).atArg u.snd).use

theorem fused (pool : Universe n s V) (h : Calc n s cs) (u : Calc n s e) :
    Calc n s (fun i => fuse (cs i) (e i)) := by
  have left : Calc n s (fun i => meeting (cs i) (e i)) :=
    h.filter (fun i C => Payment.crosses C (e i)) (fun p ctx => crosses p (u.pull Visit.i ctx))
  have rest : Calc n s (fun i => others (cs i) (e i)) :=
    h.filter (fun i C => !(Payment.crosses C (e i)))
      (fun p ctx => (crosses p (u.pull Visit.i ctx)).not)
  refine Calc.cons (a:=fun i => united (meeting (cs i) (e i))) ?_ rest
  apply mask pool
  intro J z p v ctx point
  apply Ready.calc
  apply (left.pull p ctx).any
  intro t m ref
  exact ((unmask m).atArg (point.pull Visit.i ref)).use

omit cvx cv dv fv in
theorem bitOne {f : I → Bool} (h : Ready n s f) :
    Ready n s (fun i => Quota.bit (f i)) :=
  (h.ite (h.const (1:Rat)) (h.const (0:Rat)))

theorem start (pool : Universe n s V) (h : Calc n s l) :
    Calc n s (fun i => singles (l i)) := by
  apply h.map (fun _ => single)
  intro z v t
  apply mask (pool.pull Visit.i t)
  intro J y p u ctx a
  exact (a.eq (v.pull p ctx)).calc

omit dv fv in
theorem fields {t : ∀ i, Growth.State (V i)} (h : Calc n s t) :
    Calc n s (fun i => ((t i).groups,(t i).bought,(t i).dual,(t i).asleep)) := h

omit dv fv in
theorem lot {t : ∀ i, Lot (V i)} (h : Calc n s t) :
    Calc n s (fun i => ((t i).side,(t i).amount)) := h
end Offline2087.Program
