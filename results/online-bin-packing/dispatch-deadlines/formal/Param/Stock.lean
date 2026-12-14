import Param.Scale

/-! Group r occurrences of y at a time. Every full group needs at most
τ of tiny stock. The last incomplete group has a whole extra unit. -/
noncomputable section
namespace OBP.Param.Scale
open Multiset
variable {r : ℕ} {η : ℝ} (d : Scale r η)

theorem space_grid : ∃ k : ℕ, 1-d.u = k*d.u :=
  grid_sub d.pos ⟨_,d.one_grid.symm⟩ ⟨1,by simp⟩ (by linarith [d.up])

theorem group_space {a : Bin} (h : ∀ x ∈ a, x.s = d.y) (hc : a.card ≤ r) :
    ∃ k : ℕ, 1-d.u-vol a = k*d.u := by
  rw [tiny_vol h]
  obtain ⟨j,hj⟩ := d.y_grid
  exact grid_sub d.pos d.space_grid
    ⟨a.card*j,by rw [Nat.cast_mul,mul_assoc,← hj]⟩
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hc) d.yp.le).trans d.batch)

theorem fee_id : (r:ℝ)*(d.τ/r) = d.τ := by
  rw [mul_div_cancel₀ _ d.rpos.ne']

theorem pack : d.plan.PackStock := by
  intro s m hs hm hF
  change ∀ x ∈ s, x.s = d.u at hs
  change ∀ x ∈ m, x.s = d.y at hm
  change (m.card:ℝ)*(d.τ/r)+1 ≤ vol s at hF
  change Efficient (1-d.u) (s+m)
  have fee : 0 ≤ d.τ/(r:ℝ) := div_nonneg d.tp.le d.rpos.le
  suffices ∀ n : ℕ, m.card ≤ n → Efficient (1-d.u) (s+m) from this _ le_rfl
  intro n
  induction n generalizing s m with
  | zero =>
    intro hn
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hn),add_zero]
    exact reserve_tiny d.pos d.up d.space_grid hs
  | succ n ih =>
    intro hn
    by_cases h : r ≤ m.card
    · obtain ⟨a,b,rfl,ha⟩ := split_card h
      have am : ∀ x ∈ a, x.s = d.y := fun x hx => hm x (mem_add.mpr (.inl hx))
      have bm : ∀ x ∈ b, x.s = d.y := fun x hx => hm x (mem_add.mpr (.inr hx))
      obtain ⟨k,hk⟩ := d.group_space am ha.le
      have gap : (k:ℝ)*d.u ≤ d.τ := by
        rw [tiny_vol am, ha, y] at hk
        linarith only [d.unit,hk,mul_pos d.rpos d.pos,d.pos]
      rw [card_add,ha,Nat.cast_add,add_mul,d.fee_id] at hF
      have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) b.card) fee
      obtain ⟨f,s',rfl,hf⟩ := tiny_split hs d.pos (k:=k) (by linarith)
      have hfi : vol (a+f) = 1-d.u := by rw [vol_add,hf]; linarith
      rw [vol_add,hf] at hF
      rw [card_add,ha] at hn
      have r3 := d.band.1
      rw [show f + s' + (a + b) = a+f+(s'+b) by ac_rfl]
      exact append_full hfi (ih s' b (fun x hx => hs x (mem_add.mpr (.inr hx))) bm
        (by linarith) (by omega))
    · obtain ⟨k,hk⟩ := d.group_space hm (le_of_not_ge h)
      have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m.card) fee
      have nv : 0 ≤ vol m := by rw [tiny_vol hm]; exact mul_nonneg (Nat.cast_nonneg _) d.yp.le
      obtain ⟨f,s',rfl,hf⟩ := tiny_split hs d.pos (k:=k) (by linarith [d.pos])
      rw [show f + s' + m = (m+f)+s' by ac_rfl]
      exact append_full (by rw [vol_add,hf]; linarith)
        (reserve_tiny d.pos d.up d.space_grid (fun x hx => hs x (mem_add.mpr (.inr hx))))

end OBP.Param.Scale
