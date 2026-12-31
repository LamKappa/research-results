import RP.SF165.Rate.Chart
import RP.SF165.Rate.PureConvex

namespace R65.Rate
open Cfg

theorem cut_line {f x y : ℚ}
    (h : (x ≤ f ∧ y ≤ f) ∨ (f ≤ x ∧ f ≤ y))
    (g : (2*x-1 ≤ f ∧ 2*y-1 ≤ f) ∨ (f ≤ 2*x-1 ∧ f ≤ 2*y-1)) :
    Strip (fun _ => f) (tri x y y) := by
  constructor
  · rcases h with ⟨a,b⟩|⟨a,b⟩
    · left; intro i; rcases three_cases i with rfl|rfl|rfl <;> simp only [tri_zero,tri_one,tri_two] <;> assumption
    right; intro i; rcases three_cases i with rfl|rfl|rfl <;> simp only [tri_zero,tri_one,tri_two] <;> assumption
  rcases g with ⟨a,b⟩|⟨a,b⟩
  · left; intro i; rcases three_cases i with rfl|rfl|rfl <;> simp only [tri_zero,tri_one,tri_two] <;> assumption
  right; intro i; rcases three_cases i with rfl|rfl|rfl <;> simp only [tri_zero,tri_one,tri_two] <;> assumption

theorem within_cut {k : Kind} {s f h x y q : ℚ} {P : Plan} {A : Body} {sc : Bool}
    (hx : x ≤ q) (hy : q ≤ y)
    (hs : Strip (fun _ => f) (tri x y y))
    (ha : pureCost k s f h x false sc P ≤ share s x A + σ)
    (hb : pureCost k s f h y false sc P ≤ share s y A + σ) :
    pureCost k s f h q false sc P ≤ share s q A + σ := by
  let w := lineW (locate x y q)
  obtain ⟨hu,hv,hw⟩ := locate_ok hx hy
  have hm : w.Good := lineW_ok hu hv
  have ht : w.avg (tri x y y) = q := by
    simp only [W3.avg,tri_zero,tri_one,tri_two,w,lineW,zero_mul,add_zero]
    exact hw
  have h₁ := hs.pure_avg hm k h (fun _ => s) false sc P
  rw [W3.avg_const hm,W3.avg_const hm,ht] at h₁
  apply h₁.trans
  have h₂ : w.avg (fun i => share s (tri x y y i) A + σ) = share s q A + σ := by
    simp only [share,W3.avg_add,W3.avg_mul',W3.avg_const hm,ht]
  apply le_trans _ h₂.le
  apply w.avg_mono hm
  intro i
  rcases three_cases i with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hb

/-- The endpoint q=1 always uses the extra J alternative. On the three closed
subintervals the upper bound at 1 can be weakened by dropping that alternative. -/
theorem all_cuts {k : Kind} {s f h q : ℚ} {P : Plan} {A : Body} {sc : Bool}
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : ∀ j : Cut, pureCost k s f h (j.atF f) (j == .one) sc P ≤ share s (j.atF f) A + σ) :
    pureCost k s f h q (decide (q=1)) sc P ≤ share s q A + σ := by
  by_cases eq : q = 1
  · subst q; exact he .one
  rw [decide_eq_false eq]
  have hp (j : Cut) := (pure_drop_last _ _ _ _ _ _ _ _).trans (he j)
  by_cases h₀ : q ≤ f
  · exact within_cut hq h₀
      (cut_line (.inl ⟨hf,le_rfl⟩) (.inl ⟨by linarith,by linarith⟩)) (hp .zero) (hp .fraction)
  by_cases h₁ : q ≤ (1+f)/2
  · exact within_cut (le_of_not_ge h₀) h₁
      (cut_line (.inr ⟨le_rfl,by linarith⟩) (.inl ⟨by linarith,by linarith⟩))
      (hp .fraction) (hp .middle)
  exact within_cut (le_of_not_ge h₁) hq'
    (cut_line (.inr ⟨by linarith,hf'⟩) (.inr ⟨by linarith,by linarith⟩))
    (hp .middle) (hp .one)

end R65.Rate
