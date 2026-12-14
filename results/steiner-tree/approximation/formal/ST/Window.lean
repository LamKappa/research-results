import ST.Orient
import ST.Step
import ST.Schedule

/-! The local savings theorem has no a priori height constraint. -/
namespace ST.Local

noncomputable def rates : Rates :=
  ⟨(rate1:ℝ)/endpoint,0,(rate3:ℝ)/endpoint,by positivity,le_rfl,by positivity,
    by norm_num [rate1,rate3,endpoint]⟩

def rebate (h : ℕ) : ℚ :=
  (beta (min h 12) : ℚ) / endpoint - (↑(h-12:ℕ) : ℚ)/156

variable {E : Type}

def Input.shorten (p : Input E) : Input E :=
  { p with depth := fun e => min (p.depth e) 12
           positive := fun e he => le_min (p.positive e he) (by decide)
           valid := by
             intro e he
             have q := p.valid e he
             unfold slotCount at *
             split_ifs at * <;> omega }

theorem Input.short (p : Input E) : p.shorten.Short := fun _ _ => min_le_right _ _

noncomputable def Input.loss (p : Input E) : ℝ :=
  ∑ e ∈ p.rows, ↑(p.depth e-12:ℕ) / (156:ℝ) * p.price e

theorem Input.loss_nn (p : Input E) : 0 ≤ p.loss :=
  Finset.sum_nonneg fun e he => mul_nonneg (by positivity) (p.free e he)

def Slow (f : ℕ → ℕ → ℚ) :=
  ∀ h s, 12 ≤ h → f h s ≤ f (h+1) s + 4/156

theorem offer_slow {k} (hk : k ≤ 3) (i : ℕ) : Slow (offer k i) :=
  fun _ s hh => (offer_step i k s hh hk).trans (by linarith)

theorem action_slow {i} (hi : i<128) (k : ℕ) : Slow (action i k) :=
  fun _ s hh => action_step hi k s hh

theorem Slow.collapse {f} (hh : Slow f) (h s) :
    (f (min h 12) s : ℝ) ≤ (f h s : ℝ) + 4*(↑(h-12:ℕ)/156) := by
  induction h with
  | zero => simp
  | succ h ih =>
    by_cases u : h < 12
    · rw [min_eq_left (by omega : h+1 ≤ 12),show h+1-12=0 by omega]
      simp
    have a := (show (f h s : ℝ) ≤ ((f (h+1) s + 4/156 : ℚ):ℝ) by
      exact_mod_cast hh h s (by omega))
    push_cast at a
    rw [min_eq_right (by omega : 12 ≤ h)] at ih
    rw [min_eq_right (by omega : 12 ≤ h+1),show h+1-12=h-12+1 by omega,Nat.cast_succ]
    linarith

theorem Slow.cost {f} (hh : Slow f) (p : Input E) :
    p.shorten.eval f ≤ p.eval f + 4*p.loss := by
  simp only [Input.eval, Input.shorten,Input.loss,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  apply le_trans (mul_le_mul_of_nonneg_right (hh.collapse (p.depth e) (p.slot e)) (p.free e he))
  exact le_of_eq (by ring)

variable {p : Input E} {a b : ℝ}

theorem Gain.shorten (g : Gain p a b) : Gain p.shorten (a+4*p.loss) (b+4*p.loss) := by
  refine ⟨add_nonneg g.left (mul_nonneg (by norm_num) p.loss_nn),
    add_nonneg g.right (mul_nonneg (by norm_num) p.loss_nn), ?_,?_,?_⟩
  · intro i hi
    exact ((offer_slow (by decide : 1 ≤ 3) i).cost p).trans
      (add_le_add_left (g.small i hi) _)
  · intro i hi
    exact ((offer_slow (le_refl 3) i).cost p).trans (add_le_add_left (g.large i hi) _)
  intro i hi
  obtain ⟨k,hk,h,u⟩ := g.dynamic i hi
  exact ⟨k,hk,((action_slow hi k).cost p).trans (add_le_add_left h _),
    fun eq => ((action_slow hi 5).cost p).trans (add_le_add_left (u eq) _)⟩

noncomputable def Input.credit (p : Input E) : ℝ :=
  ∑ e ∈ p.rows, (rebate (p.depth e) : ℝ) * p.price e

theorem Input.credit_eq (p : Input E) :
    p.credit = (1/(endpoint:ℝ)) *
      (∑ e ∈ p.rows, (beta (min (p.depth e) 12) : ℝ) * p.price e) - p.loss := by
  simp only [credit,rebate,loss,Rat.cast_sub,Rat.cast_div,Rat.cast_intCast,
    Rat.cast_natCast,Rat.cast_ofNat,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Local majorization for every nonnegative price vector, every height,
and arbitrary multiplicities of the four kinds of observations. -/
theorem Gain.any_height (g : Gain p a b) : p.credit ≤ rates.r*a + rates.t*b := by
  have e := g.shorten.bound p.short
  rw [p.credit_eq]
  simp only [Input.shorten] at e
  have t := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 1/endpoint by positivity)
  norm_num [rates,rate1,rate3,endpoint] at t ⊢
  linarith [p.loss_nn]
end ST.Local
