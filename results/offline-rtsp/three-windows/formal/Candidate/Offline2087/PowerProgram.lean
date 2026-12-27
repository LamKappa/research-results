import Candidate.Offline2087.Preparation
import Candidate.Offline2087.ListProgram
namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Growth Quota


theorem index {A : Type} [DecidableEq A] (v : A) (l : List A) : prior v l=l.idxOf v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : a=v
    · subst a;simp [prior,countMarker]
    · have t : prior v (a::l)=prior v l+1 := by simp [prior,countMarker,e]
      rw [t,ih];simp [List.idxOf_cons,e]

variable {I : Type} {n : I → Nat} {s : I → Expr}
    {x k : I → Nat} {V : I → Type} [cv : ∀ i, Codec (V i)]
    {l : ∀ i, List (V i)} {a : ∀ i, V i}

theorem power (base : Ready n s x) (times : Unary n s k) :
    Ready n s (fun i => x i ^ k i) := by
  have h := (times.asList.copies base).natProd
  exact h.same (fun i => by
    rw [List.length_replicate]
    generalize k i=m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ,List.foldr_cons,ih,Nat.pow_succ,Nat.mul_comm])

theorem wordSum (input : Calc n s l) {f : ∀ i, V i → Nat}
    (score : Apply n s f) : Ready n s (fun i => ((l i).map (f i)).sum) :=
  (input.vector score).use.natSum.same (fun i => by
    generalize (l i).map (f i)=t
    induction t with
    | nil => rfl
    | cons h t ih => rw [List.foldr_cons,ih,List.sum_cons])

theorem major {t : I → Rat} (h : Ready n s t) :
    Ready n s (fun i => Request.major (t i)) :=
  h.floor.posPart.add (h.const 1)

variable [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]

theorem indexBits (h : Calc n s l) (x : Calc n s a) :
    Unary n s (fun i => (l i).idxOf (a i)) := by
  have eq := h.map (fun i v => !decide (v=a i))
    (fun p ctx => (p.eq (x.pull Visit.i ctx)).not.calc)
  have count := eq.use.marker.fst
  have first := take h count
  apply first.asDisplay.num.asList.same
  intro i
  change List.replicate ((l i).take (prior (a i) (l i))).length ()=_
  rw [index,List.length_take,Nat.min_eq_left (List.idxOf_le_length ..)]

theorem changed (h : Calc n s l) {c : ∀ i, V i → Rat}
    (f : Apply n s c) (r : Ready n s k) :
    Apply n s (fun i => perturb (l i) (c i) (k i)) := by
  have den := (h.common f).mul (power r h.asDisplay.num)
  intro J z p e ctx q
  have col := power (r.pull p ctx) (indexBits (h.pull p ctx) q)
  exact ((f p e ctx q).use.ratAdd
    (col.ofNat.ratDiv (den.pull p ctx).ofNat)).calc

end Offline2087.Program
