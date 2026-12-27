import Candidate.Offline2087.RootFloor
import Candidate.Offline2087.ListProgram
import Candidate.BitDrive
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Bit OnlineRTSP.Stack

/-- Service is available in the first color whose right endpoint is
at least the release. Travel is charged at its left-closed departure bin.
These conventions differ at the internal time boundaries. -/
def firstAllowed (m : Nat) (δ t : Rat) : Color m :=
  ⟨min ((t/δ).ceil.toNat-1) m,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

variable {t u δ : Rat} {m : Nat}
theorem ceil_step (p : 0<δ) (n : Nat) :
    (t/δ).ceil≤(n:Int)+1 ↔ t≤((n:Rat)+1)*δ := by
  rw [Rat.ceil_le_iff,Rat.intCast_add,Rat.intCast_one,Rat.intCast_natCast]
  have e := Rat.div_mul_cancel (a:=t) (Rat.ne_of_gt p)
  constructor
  · intro h
    have k := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
    rw [e] at k;exact k
  · intro h;apply Rat.le_of_mul_le_mul_right _ p;rw [e];exact h

theorem first_allowed_iff (p : 0<δ) (bound : t≤((m:Rat)+1)*δ) (i : Color m) :
    (firstAllowed m δ t).val≤i.val ↔ t≤endAt δ i := by
  have h := (ceil_step p m).mpr bound
  rw [endAt,←ceil_step p]
  simp only [firstAllowed];omega

theorem can_depart (p : 0<δ) (m : Nat) (h : t≤u) :
    (firstAllowed m δ t).val≤(bin m δ u).val := by
  have b := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [←Rat.div_def,←Rat.div_def] at b
  have k : (t/δ).ceil≤(u/δ).floor+1 :=
    Rat.ceil_le_iff.mpr (Rat.le_trans b (Rat.le_of_lt (Rat.lt_floor_add_one _)))
  simp only [firstAllowed,bin];omega

/-- Binary implementation. Subtraction of one saturates at zero. -/
theorem first_allowed_code {I : Type} {n : I → Nat} {s : I → Expr} {x y : I → Rat}
    (m : Nat) (d : Ready n s x) (v : Ready n s y) :
    Calc n s (fun i => firstAllowed m (x i) (y i)) := by
  have c := (v.ratDiv d).ratNeg.floor.intNeg.posPart
  have b := c.sub (c.const 1)
  have k : Ready n s (fun i => (firstAllowed m (x i) (y i)).val) :=
    ((b.le (b.const m)).ite b (b.const m)).same
      (fun i => by simp only [firstAllowed,Nat.min_def,decide_eq_true_eq,Rat.ceil_eq_neg_floor_neg])
  exact k
end Offline2087.Root
