import Candidate.Offline2087.LPPoint
import Candidate.Offline2087.PowerProgram

namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope OnlineRTSP.Bit OnlineRTSP.Stack
variable {I : Type} {n : I → Nat} {s : I → Expr} {E : I → Type}
    [cv : ∀ i, Codec (E i)] [dv : ∀ i, DecidableEq (E i)] [fv : ∀ i, Faithful (E i)]
    {l pool : ∀ i, List (E i)} {B K D : I → Nat} {a : ∀ i, E i}
    {sep : ∀ i, SelectRule (E i)}

omit cv dv fv in
theorem base_code (h : Ready n s B) (k : Ready n s D) :
    Ready n s (fun i => radix (B i) (D i)) :=
  ((k.mul k).mul (h.add (k.const 1))).add (k.const 1)
omit cv dv fv in
theorem unit_code (h : Ready n s B) (k : Ready n s D) :
    Ready n s (fun i => unit (B i) (D i)) :=
  k.grid.mul (h.add (k.const 1))

theorem key_code (h : Calc n s l) (v : Ready n s B) (k : Ready n s D) :
    Apply n s (fun i => key (l i) (B i) (D i)) := by
  intro J z p x ctx a
  exact (Program.power ((base_code v k).pull p ctx) (Program.indexBits (h.pull p ctx) a)).calc

theorem target_code (h : Calc n s l) (v : Ready n s B) (k : Ready n s D) (u : Calc n s a) :
    Apply n s (fun i => refineAt (l i) (B i) (D i) (a i)) := by
  intro J z p x ctx a
  have t := (unit_code v k).pull p ctx
  have key := key_code h v k p x ctx a
  have pin := a.eq (u.pull p ctx)
  exact ((t.mul key.use).add (pin.ite (pin.const 1) (pin.const 0))).calc.same
    (fun j => by simp only [refineAt,coefficient,decide_eq_true_eq])

theorem entries (table : SelectTime n s pool sep) (all : Pool n s pool)
    (h : Calc n s l) (u : Calc n s a) (v : Ready n s B) (k : Ready n s K) :
    Apply n s (fun i => entry (pool i) (a i) (l i) (B i) (K i) (sep i)) := by
  have d := h.asDisplay.num.gridBound k
  have value := table.value all h u v k (key_code h v d)
  have sub := (unit_code v d).ofNat.ratMul value
  intro J z p x ctx item
  have label := target_code (h.pull p ctx) (v.pull p ctx) (d.pull p ctx) item
  have o := (table.pull p ctx).value (all.pull p ctx) (h.pull p ctx) (u.pull p ctx)
    (v.pull p ctx) (k.pull p ctx) label
  exact (o.ratSub (sub.pull p ctx)).calc

theorem point_program (table : SelectTime n s pool sep) (all : Pool n s pool)
    (h : Calc n s l) (u : Calc n s a) (v : Ready n s B) (k : Ready n s K) :
    Calc n s (fun i => recover (pool i) (a i) (l i) (B i) (K i) (sep i)) := by
  have bit := table.test all h u v k
  have get := h.save (entries table all h u v k)
  have none : Calc n s (fun i => (Option.none : Option (Stored.Table (E i) Rat))) :=
    PT.const h.input .tip
  exact Calc.ifThen bit get.some none

end Offline2087.LP
