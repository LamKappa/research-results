/- C21 adaptation of RP/SF167/Truncated.lean, SHA-256 ebf7c3f2f3228c53374aab0afd05beae457a656c32c6453dafe0a4a5c3412f8d. -/
import RP.SF165.Sale.FiniteDesk
import RP.SF167.Truncated
namespace Tempo.Joint
open Finset QCode R65.Sale
variable {I : Type} {m : I → Scale} {x : I → Word} {q : I → ℚ}

def ceilingSteps : ℕ := 10^27*R65.Sale.M
theorem enoughSteps : 1 ≤ ceilingSteps :=
  one_le_mul_of_one_le_of_one_le (by norm_num : 1≤(10:ℕ)^27) R65.Sale.M_pos
theorem clipped65 (q : ℚ) :
    0 ≤ clip q ∧ clip q/tick ≤ (ceilingSteps:ℚ) := by
  refine ⟨le_max_left ..,(div_le_iff₀ posTick).mpr ?_⟩
  apply (max_le cap_pos.le (min_le_left ..)).trans
  unfold ceilingSteps tick
  push_cast
  have hh : 0 < (R65.Sale.M:ℚ) := ref_pos
  unfold refundCap
  field_simp
  norm_num [ε,massCap,R65.Cfg.ε,R65.Cfg.vmax]
theorem truncated65 (q : ℚ) :
    ∃ n:ℕ,n≤ceilingSteps ∧ (n:ℚ)*tick=truncate (clip q) ∧
       integerBelow ceilingSteps (clip q/tick)=n := by
  let v := clip q/tick
  have h₀ := div_nonneg (clipped65 q).1 posTick.le
  have he := Nat.floor_le h₀
  have hv : ⌊v⌋₊≤ceilingSteps := by exact_mod_cast he.trans (clipped65 q).2
  exact ⟨_,hv,rfl,integer_eq hv ⟨he,Nat.lt_floor_add_one v⟩⟩
theorem Ready.trimValue65 (h : Ready m x q) :
    Ready m x (fun i => truncate (clip (q i))) := by
  have hc : Ready m x (fun i => clip (q i)) := (Ready.fixed m x 0).ratMax ((Ready.fixed m x massCap).ratMin h)
  have he := (Meter.fixed m x ceilingSteps).integerBelow (hc.div (Ready.fixed m x tick))
  apply (he.coe.mul (Ready.fixed _ _ tick)).change
  intro i
  obtain ⟨n,_,hp,hn⟩ := truncated65 (q i)
  exact (congrArg (fun n : ℕ => (n:ℚ)*tick) hn).trans hp
end Tempo.Joint
