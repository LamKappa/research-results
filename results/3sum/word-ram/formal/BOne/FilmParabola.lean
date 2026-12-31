import BOne.FilmPartition

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! A strict quadratic test replaces a Riemann-integral passage.
The offsets have sum -1 and sum of squares at least m/3. -/

theorem moment1 (m : ℕ) :
    ∑ j : Fin m, ((j.val:ℝ)+1) = (m:ℝ)*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

theorem moment2 (m : ℕ) :
    ∑ j : Fin m, ((j.val:ℝ)+1)^2 = (m:ℝ)*(m+1)*(2*m+1)/6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

theorem offsets {m : ℕ} (hm : 0 < m) :
    (∑ j : Fin m, fraction j) = -1 ∧ (m:ℝ)/3 ≤ ∑ j : Fin m, (fraction j)^2 := by
  constructor
  · simp only [fraction,sum_sub_distrib,←sum_div,←mul_sum,moment1,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp
    ring
  have hh (j : Fin m) : fraction j ^ 2 =
      1 - 4/m*((j.val:ℝ)+1) + 4/(m:ℝ)^2*((j.val:ℝ)+1)^2 := by
    unfold fraction
    ring
  simp only [hh]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,moment1,moment2,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp
  nlinarith

def ChordMean (g : ℝ → ℝ) :=
  ∀ t : ℝ, 0 < t → t < 1 → ∀ r : ℝ, 0 < r → r < t → r < 1-t →
    ∀ m : ℕ, 0 < m → (∑ j : Fin m, g (t + r*fraction j)) / m ≤ g t

theorem no_parabola (g : ℝ → ℝ) (hg : ChordMean g) {t a e : ℝ} (ht : 0 < t) (ht' : t < 1)
    (he : 0 < e)
    (h : ∀ u, 0 ≤ t+u → t+u ≤ 1 → g t + a*u + e*u^2 ≤ g (t+u)) : False := by
  let r := min t (1-t)/2
  have hr : 0 < r := by
    apply half_pos
    exact lt_min ht (sub_pos.mpr ht')
  have h1 : r < t := by dsimp [r];linarith [min_le_left t (1-t)]
  have h2 : r < 1-t := by dsimp [r];linarith [min_le_right t (1-t)]
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (3*(a*r)/(e*r^2)))
  have pos : 0 < m := by exact_mod_cast (le_max_left _ _).trans_lt hm
  have hb := (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt hm)
  have hh := (div_le_iff₀ (by positivity : (0:ℝ)<m)).mp (hg t ht ht' r hr h1 h2 m pos)
  have hx (j : Fin m) : g t + a*r*fraction j + (e*r^2)*(fraction j)^2 ≤
      g (t+r*fraction j) := by
    have hl := mul_le_mul_of_nonneg_left (frac j).1 hr.le
    have hu := mul_le_mul_of_nonneg_left (frac j).2 hr.le
    exact le_trans (le_of_eq (by ring)) (h _ (by linarith) (by linarith))
  have hz := (sum_le_sum (fun j _ => hx j)).trans hh
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←mul_sum,(offsets pos).1] at hz
  linarith only [hz,hb,mul_le_mul_of_nonneg_left (offsets pos).2
    (by positivity : 0 ≤ e*r^2)]

theorem concave (g : ℝ → ℝ) (hc : ContinuousOn g (Set.Icc 0 1)) (hg : ChordMean g)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)*g 0 + t*g 1 ≤ g t := by
  by_contra! bad
  let e := ((1-t)*g 0+t*g 1-g t)/2
  have he : 0 < e := half_pos (sub_pos.mpr bad)
  let L := fun s => g s - ((1-s)*g 0+s*g 1) + e*s*(1-s)
  have lo : L t < 0 := by
    have h : t*(1-t) ≤ 1 := by nlinarith only [sq_nonneg (t-1/2)]
    have hu := mul_le_mul_of_nonneg_left h he.le
    unfold L
    linarith only [hu,he,show e=((1-t)*g 0+t*g 1-g t)/2 from rfl]
  have hd : ContinuousOn L (Set.Icc 0 1) := by unfold L;fun_prop
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ hd
  have hn := (hmin ht).trans_lt lo
  have h0 : 0 < x := hx.1.lt_of_ne (by intro h;rw [←h] at hn;simp [L] at hn)
  have h1 : x < 1 := hx.2.lt_of_ne (by intro h;rw [h] at hn;simp [L] at hn)
  refine no_parabola g hg (a:=g 1-g 0-e+2*e*x) h0 h1 he ?_
  intro u hu hv
  have he' : L x ≤ L (x+u) := hmin (show x+u ∈ Set.Icc (0:ℝ) 1 from ⟨hu,hv⟩)
  unfold L at he'
  linarith only [he']

end BOne.Filtration
