import Param.Gains
import Param.Blocks

/-! Complete the opening bin with an integral number of tiny items,
and discharge the exact transfer obligations for all three outcomes. -/
noncomputable section
namespace OBP.Param.Scale
open Multiset
variable {r : ℕ} {η : ℝ} (d : Scale r η)

theorem prefix_case {k n : ℕ} (hn : ((n:ℝ)+1)*d.u = d.X) (hk : k < n) :
    ∃ f : ℕ, d.plan.Outcome (d.u ::ₘ d.u ::ₘ 0) (replicate k d.u) 0 f := by
  have x : d.u+d.u+k*d.u ≤ d.X := by
    have h : (k:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    linarith only [hn,mul_le_mul_of_nonneg_right h d.pos.le]
  have p : 0 ≤ (k:ℝ)*d.u := mul_nonneg (Nat.cast_nonneg _) d.pos.le
  have grid : ∃ i : ℕ, d.u+d.u = i*d.u := ⟨2,by push_cast; ring⟩
  obtain ⟨f,hf⟩ := grid_sub d.pos ⟨_,d.one_grid.symm⟩ grid (by linarith [d.xu])
  have cap := d.uu.trans d.ycap
  refine ⟨f,?_,?_,fun _ h => eq_of_mem_replicate h,by simp,?_⟩
  · simp only [sum_cons,sum_zero,add_zero,plan]; linarith
  · simp [cap,plan]
  simp only [plan,card_cons,card_zero,Nat.cast_add,Nat.cast_one,Nat.cast_zero,sum_zero,
    sum_replicate,nsmul_eq_mul,zero_mul,sub_zero,add_zero]
  have g := d.early_gain x
  have lo : -1 ≤ (k:ℝ)*d.u-f*d.u := by linarith [d.pos]
  have hi : (k:ℝ)*d.u-f*d.u ≤ 0 := by linarith [d.xu]
  have bonus := mul_nonpos_of_nonneg_of_nonpos d.bounds.bonus hi
  change (d.γ-alpha r)*_ ≤ 0 at bonus
  rw [show d.u+d.u+(k:ℝ)*d.u-1 = (k:ℝ)*d.u-f*d.u by linarith only [hf]] at g
  exact ⟨lo,by linarith only [g,bonus],by linarith only [g,d.low]⟩

theorem block_case {n i q : ℕ} (hn : ((n:ℝ)+1)*d.u = d.X)
    (z : ℝ) (hz : z ≤ d.y) (grid : ∃ j : ℕ, z = j*d.u)
    (fit : z+(i*d.b+d.u) ≤ 1) (lo : q*(d.τ/r) ≤ d.net i z)
    (gain : (ratio r-d.ρ)/2 ≤ i+2-d.ρ-d.γ*(d.net i z+q*d.y)) :
    ∃ f : ℕ, d.plan.Outcome (z ::ₘ (replicate i d.b + (d.u ::ₘ 0)))
      (replicate n d.u) (replicate q d.y) f := by
  obtain ⟨b',hb⟩ := d.b_grid
  have scaled : ∃ j : ℕ, (i:ℝ)*d.b = j*d.u :=
    ⟨i*b',by rw [Nat.cast_mul,mul_assoc,← hb]⟩
  obtain ⟨f,hf⟩ := grid_sub d.pos ⟨_,d.one_grid.symm⟩
    (grid_add grid (grid_add scaled ⟨1,by simp⟩)) fit
  refine ⟨f,?_,?_,fun _ h => eq_of_mem_replicate h,fun _ h => eq_of_mem_replicate h,?_⟩
  · simp only [plan,sum_cons,sum_add,sum_zero,sum_replicate,nsmul_eq_mul,add_zero]
    linarith
  · intro a ha
    change a ≤ η
    rcases mem_cons.mp ha with rfl|ha
    · exact hz.trans d.ycap
    rcases mem_add.mp ha with ha|ha
    · exact (eq_of_mem_replicate ha).le.trans (d.bu.trans d.ycap)
    have ha' : a = d.u := by simpa using ha
    exact ha'.le.trans (d.uu.trans d.ycap)
  have changeF : (n:ℝ)*d.u-f*d.u = d.net i z := by
    unfold net
    linarith only [hn,hf]
  simp only [plan,card_cons,card_add,card_replicate,card_zero,Nat.cast_add,Nat.cast_one,
    sum_replicate,nsmul_eq_mul,zero_add,changeF]
  have bonus := mul_nonneg d.bounds.bonus (sub_nonneg.mpr lo)
  change 0 ≤ (d.γ-alpha r)*_ at bonus
  exact ⟨by linarith only [lo],by linarith only [gain],by linarith only [gain,bonus,d.low]⟩

theorem phases : d.plan.Phases := by
  intro S start step
  obtain ⟨n,hn⟩ := d.X_grid
  rcases d.branches step start n hn with ⟨L,k,hk,h⟩|⟨L,i,q,hi,hir,hq,h⟩|⟨L,h⟩
  · obtain ⟨f,hf⟩ := d.prefix_case hn hk
    exact ⟨L,_,_,_,f,by simpa only [add_zero] using h,hf⟩
  · obtain ⟨fit,lo,_,gain⟩ := d.opening_y hir hq
    obtain ⟨f,hf⟩ := d.block_case hn d.y le_rfl d.y_grid fit lo gain
    exact ⟨L,_,_,_,f,h,hf⟩
  · obtain ⟨fit,lo,_,gain⟩ := d.final_b
    obtain ⟨f,hf⟩ := d.block_case hn d.b d.bu d.b_grid fit lo gain
    exact ⟨L,_,_,_,f,h,hf⟩

end OBP.Param.Scale
