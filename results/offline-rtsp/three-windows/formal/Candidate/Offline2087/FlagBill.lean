import Candidate.Offline2087.Carried
import Candidate.Offline2087.DiscountF
import Candidate.Offline2087.Crossings
namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

open Tail (a z)
variable {C V : Type} [DecidableEq C] [DecidableEq V]
    {r : Roll C V} {t : Circle.Cell} {u : Tape V} {i : ArcId V}
    {g : Paint C V} {claim : V → C}

def cost (r : Roll C V) (u : Tape V) (t : Circle.Cell) :=
  2*sumOn (branch r u t) (fare r.b.d)
def phaseAt (r : Roll C V) (u : Tape V) :=
  cheapest (cost r u) (r.cells.headD (0,0)) r.cells
def gross (r : Roll C V) := r.h+(r.s-Tail.a)

theorem chance (h : r.Long) (v : Useful r u) (k : i∈u) :
    (Roll.law h).prob (fun t => flag r u t i) ≤
      max 0 (lateFee r u i-a)/gross r := by
  let x := (orient i).2
  let j := r.b.first (origin r.b u x)
  have n (p : Rat) (n : 0≤p) : 0≤p/gross r := by
    have u : 0<gross r := by have := v.fromA;have := h.pos;unfold gross;grind
    rw [Rat.div_def];exact Rat.mul_nonneg n (Rat.le_of_lt (Rat.inv_pos.mpr u))
  by_cases t : r.s < lateFee r u i
  · have main := (v.live i k t).2
    have value : r.b.axis.left j=lateFee r u i := rfl
    have bound : lateFee r u i≤1 := value ▸ (h.good.axis.unit j).2
    have unit : z≤r.h+(r.s-a) := by unfold z;have := h.room;grind
    have eye := h.mean j x main
    have delta : r.delay j=max 0 (lateFee r u i-r.s) := by rw [Roll.delay,value]
    apply Rat.le_trans _ (amortize bound v.fromA h.modest h.pos unit)
    rw [←delta,←eye]
    apply Mix.mono
    intro t₀ _
    change (if flag r u t₀ i then (1:Rat) else 0)≤Circle.test (r.delay j) (mark r x t₀)
    rw [delta,flag]
    unfold Circle.test x;split <;> grind
  · have f (x) (_ : x ∈ (Roll.law h).rows) : flag r u x i=false := by simp [flag,t]
    rw [Mix.impossible _ _ f]
    exact n _ (by grind)

theorem cost_sum (r : Roll C V) (u : Tape V) (t : Circle.Cell) :
    cost r u t=sumOn u (fun i => if flag r u t i then 2*fare r.b.d (orient i) else 0) := by
  rw [cost,branch,sum_map,Rent.filter_sum,←sum_left]
  apply sumOn_congr;intro i _
  split <;> grind

theorem expected (h : r.Long) (v : Useful r u) :
    (Roll.law h).avg (cost r u) ≤ penalty r.b u/gross r := by
  have q := (Roll.law h).events u (flag r u)
    (fun i => 2*fare r.b.d (orient i))
  rw [Mix.agree _ (fun t _ => cost_sum r u t),q]
  rw [penalty,Rat.div_def,←sum_scale]
  apply sumOn_mono
  intro i m
  have z := Rat.mul_le_mul_of_nonneg_right (chance h v m)
    (Rat.mul_nonneg (show (0:Rat)≤2 by decide) (show 0≤fare r.b.d (orient i) from r.b.d.pos ..))
  rw [Rat.div_def] at z
  unfold excess;unfold lateFee at z;grind

theorem pick_fee (h : r.Long) (v : Useful r u) :
    phaseAt r u ∈ r.cells ∧ cost r u (phaseAt r u) ≤ penalty r.b u/gross r := by
  have b : r.cells.headD (0,0)∈r.cells := by
    obtain ⟨x,p⟩ := (Roll.law h).inhabited
    change x∈r.cells at p
    generalize r.cells=l at p ⊢
    cases l with
    | nil => contradiction
    | cons x l => exact .head _
  have z := (Roll.law h).rep (cost r u) (x:=r.cells.headD (0,0)) b
  exact ⟨z.1,Rat.le_trans z.2 (expected h v)⟩
end Offline2087.Follow
