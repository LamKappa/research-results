import Candidate.Offline2087.ComparisonA
import Candidate.BitBisect
namespace Offline2087.Priority
open OnlineRTSP OnlineRTSP.Network Color Channel Offer Quota Island

namespace Request
variable {V : Type} [DecidableEq V] {q : Request V}
    {m : Fraction V V} {x y r v i : V} {e : ArcId V} {g : Graph V}
    {s : Slot} {B : Nat} {T : Rat}

variable (q)
def unit : Nat := OnlineRTSP.Flow.common q.c (Network.complete q.vs)
def costIn (L : Family V) := ((q.unit:Rat)*price q.c L).floor.toNat
def probe (k : Nat) := q.run q.c ((k:Rat)/q.unit)
def test (k : Nat) := (q.probe k).isSome
def first := Polytope.binaryMin q.test (q.costIn q.star)
def answer := (q.probe q.first).getD []

omit [DecidableEq V] in
theorem unit_pos : 0<(q.unit:Rat) := Rat.natCast_pos.mpr (OnlineRTSP.Flow.common_positive ..)

variable {q}
namespace Valid
variable (a : q.Valid)
include a

omit [DecidableEq V] in
theorem integral (L : Family V) : IntegralAt q.unit (price q.c L) := by
  apply IntegralAt.sum
  intro t _
  unfold charge Priority.length
  exact IntegralAt.sum (fun e _ =>
    IntegralAt.common (Network.complete q.vs) q.c (Stored.all_edges q.vs a.full e))

omit [DecidableEq V] in
theorem exact_cost (L : Family V) : (q.costIn L:Rat)/q.unit=price q.c L := by
  have k : 0≤price q.c L := nn_sum (fun t _ =>
    nn_sum (l:=moves t.1 t.2) (fun e _ => a.nonneg e))
  obtain ⟨z,e⟩ := a.integral L
  have n := Rat.mul_nonneg (Rat.le_of_lt q.unit_pos) k
  rw [e] at n
  rw [costIn,e,Rat.floor_intCast,←Rat.intCast_natCast,Int.toNat_of_nonneg (Rat.intCast_nonneg.mp n),
    ←e,Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt q.unit_pos)]

theorem monotone : Polytope.Upward q.test := by
  intro i j u k
  have n : (i:Rat)/q.unit ≤ (j:Rat)/q.unit := by
    apply Rat.le_of_mul_le_mul_right _ q.unit_pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt q.unit_pos),Rat.div_mul_cancel (Rat.ne_of_gt q.unit_pos)]
    exact Rat.natCast_le_natCast.mpr u
  rw [test,probe,a.present] at k ⊢
  obtain ⟨z,t⟩ := k
  exact ⟨z,t.resp,t.complete,t.cap,t.price,t.rooted,t.balanced,Rat.le_trans t.paid n⟩

theorem offer (L : Family V) (m : q.Responsible L) : q.test (q.costIn L)=true := by
  rw [test,probe,a.exact_cost]
  exact a.compete a.nonneg m

theorem result : Forest q q.answer ∧
    ∀ L, q.Responsible L → sumOn q.answer q.c≤price q.c L := by
  obtain ⟨p,small⟩ := Polytope.optimize a.monotone (a.offer q.star a.full_star)
  have h := a.succeeds a.nonneg ((q.first:Rat)/q.unit)
  have h₁ : (q.probe q.first).isSome=true := p
  change (match q.probe q.first with
    | none => ¬∃ m, q.data.sys.Directed (q.charged q.c) ((q.first:Rat)/q.unit) q.maxCount m
    | some g => Forest q g ∧ sumOn g q.c≤(q.first:Rat)/q.unit) at h
  cases e : q.probe q.first with
  | none => rw [e] at h₁;contradiction
  | some w =>
    rw [e] at h
    unfold answer;rw [e]
    refine ⟨h.1,?_⟩
    intro L t
    apply Rat.le_trans h.2
    have k : q.first≤q.costIn L := small _ (a.offer L t)
    rw [←a.exact_cost L,Rat.div_def,Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr k)
      (Rat.le_of_lt (Rat.inv_pos.mpr q.unit_pos))

end Valid
end Request
end Offline2087.Priority
