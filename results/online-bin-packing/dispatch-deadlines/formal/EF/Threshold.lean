import EF.Switch

noncomputable section
namespace OBP.EF
namespace Switch
open Multiset

variable {k : ℕ} {e θ H t : ℝ}

theorem offline (n : ℕ) (hn : (n : ℝ) ≤ t) :
    ∃ r b p : Bin, (rounds k H e n : Bin) = r + (b+p) ∧ Full n r ∧
      Uniform t H (1/3+3*e) (n*2) b ∧ Uniform t H e (n*(2*k+7)) p := by
  induction n with
  | zero => exact ⟨0,0,0,by simp [rounds],Full.nil,by simpa using Uniform.zero t H (1/3+3*e),
      by simpa using Uniform.zero t H e⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have h : (n:ℝ) ≤ t := by linarith
    obtain ⟨r,b,p,eq,fr,ub,up⟩ := ih h
    let z := tiny n H e
    let y := lead n e
    let a' := a n e
    let b' := long n H e
    let d := last n e
    let R := d ::ₘ a' ::ₘ a' ::ₘ ({y} : Bin)
    have f : Full 1 R := by
      apply Full.single (t:=n)
      · simp [Covers,R,d,last,a',a,y,lead]
      · simp [R,d,last,a',a,y,lead]; ring
    rw [Nat.succ_mul,Nat.succ_mul]
    refine ⟨r+R,b+replicate 2 b',p+replicate (2*k+7) z,?_,fr.add f,
      ub.join (.repeat h le_rfl rfl _),up.join (.repeat h le_rfl rfl _)⟩
    change d ::ₘ a' ::ₘ b' ::ₘ a' ::ₘ b' ::ₘ y ::ₘ
      ((List.replicate (2*k+7) z ++ rounds k H e n : List Item) : Bin) = _
    rw [← coe_add,eq,coe_replicate]
    rw [show replicate 2 b' = b' ::ₘ ({b'} : Bin) by rw [replicate_succ,replicate_one]]
    simp only [R,← singleton_add,add_assoc,add_comm,add_left_comm]

def S (k K : ℕ) := K*(3*k+23)
def R (k K : ℕ) := K*(4*k+29)
def family (k : ℕ) (e : ℝ) (K : ℕ) :=
  points (S k K) e (R k K) (rounds k ((S k K : ℝ) + R k K) e (S k K))

theorem complete (grid : Grid k e θ) (K : ℕ) :
    Full (S k K+R k K) (family k e K : Bin) := by
  let t := (S k K:ℝ)
  let H := t + (R k K:ℝ)
  let L := K * (k+6)
  have hr : R k K = S k K + L := by unfold R S L; ring
  obtain ⟨r,b,p,eq,fr,ub,up⟩ := offline (k:=k) (e:=e) (H:=H) (S k K) (t:=t) le_rfl
  obtain ⟨o,eo,co,po⟩ := split_points (e:=e) (rounds k H e (S k K)) (R k K)
    (show t+(R k K:ℝ) ≤ H from le_rfl)
  have hp : S k K * (2*k+7) = S k K * (k+1) + L*(3*k+23) := by unfold S L; ring
  rw [hp] at up
  obtain ⟨u,v,he,hu,hv⟩ := uniform_split up
  have base := grid.eq
  have first := ub.rows.overlay hu.rows
  have rest := hv.rows
  have ef : (↑(2:ℕ):ℝ)*(1/3+3*e) + ↑(k+1)*e = 1-e := by push_cast; linarith
  have er : (↑(3*k+23):ℝ)*e = 1-e := by push_cast; linarith
  rw [ef] at first
  rw [er] at rest
  have all : Rows t H (1-e) (R k K) (b+p) := by
    rw [hr,he,← add_assoc]
    exact first.join rest
  have closed := all.finish co po
  change Full _ (points t e (R k K) (rounds k H e (S k K)) : Bin)
  rw [eo,eq,add_assoc]
  exact fr.add closed

theorem example_counts (grid : Grid k e θ) (K : ℕ) :
    ∃ xs, Valid xs ∧ opt xs = S k K+R k K ∧
      ∀ A, Obeys A (Hybrid θ) → cost A xs = 4*S k K+R k K := by
  let t := (S k K:ℝ)
  let H := t + (R k K:ℝ)
  have onl (A : Online) (h : Obeys A (Hybrid θ)) :
      Ready A (family k e K) (4*S k K+R k K) H := by
    have g := online grid h (S k K) (H:=H) (by unfold H t; exact le_add_of_nonneg_right (by positivity))
    exact g.points h (by positivity) grid.pos (by linarith [grid.small]) _
  have hv := (onl _ (obeys_make (hybrid_possible θ))).1
  exact ⟨_,hv,(complete grid K).exact hv, fun A h => (onl A h).2.2.2⟩

theorem grid_exists (hθ : θ < 1/3) : ∃ k e, Grid k e θ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (5/(1/3-θ))
  have den : 0 < 3*(k:ℝ)+24 := by positivity
  refine ⟨k,1/(3*k+24),div_pos one_pos den,?_,?_,?_⟩
  · rw [div_le_iff₀ den]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  · field_simp
  · rw [lt_sub_comm,← mul_div_assoc,div_lt_iff₀ den]
    have hb := (div_lt_iff₀ (sub_pos.mpr hθ)).mp hk
    linarith

theorem bad (hθ : θ < 1/3) : ∃ A, Obeys A (Micro θ) ∧
    ∀ (C : ℝ) (m : ℕ), ∃ xs, Valid xs ∧ m ≤ opt xs ∧
      (16:ℝ)/7 * opt xs + C < cost A xs := by
  obtain ⟨k,e,hg⟩ := grid_exists hθ
  have act := obeys_make (hybrid_possible θ)
  refine ⟨_,hybrid_micro act,?_⟩
  intro C m
  obtain ⟨K,hK⟩ := exists_nat_gt (max C m)
  obtain ⟨hc,hm⟩ := max_lt_iff.mp hK
  have hm' : m < K := by exact_mod_cast hm
  obtain ⟨xs,hv,ho,ha⟩ := example_counts hg K
  refine ⟨xs,hv,?_,?_⟩
  · rw [ho]; unfold S R; rw [Nat.mul_add]; omega
  rw [ha _ act,ho]
  unfold S R
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) K]

end Switch

/-- Exact cutoff for a uniform worst-case guarantee, including arbitrary
fixed additive constants that may depend on the algorithm. -/
theorem threshold (θ : ℝ) :
    (∀ A, Obeys A (Micro θ) → ∃ C : ℝ, ∀ xs, Valid xs →
      (cost A xs : ℝ) ≤ 16/7 * opt xs + C) ↔ 1/3 ≤ θ := by
  constructor
  · intro h
    by_contra! he
    obtain ⟨A,ha,bad⟩ := Switch.bad he
    obtain ⟨C,hc⟩ := h A ha
    obtain ⟨xs,hv,_,hx⟩ := bad C 0
    exact hx.not_ge (hc xs hv)
  intro hθ A ha
  exact ⟨0, fun xs hv => by linarith only [optimal_upper (micro_protected hθ ha) xs hv]⟩

theorem threshold_absolute (θ : ℝ) :
    (∀ A, Obeys A (Micro θ) → ∀ xs, Valid xs →
      (cost A xs : ℝ) ≤ 16/7 * opt xs) ↔ 1/3 ≤ θ := by
  refine ⟨fun h => (threshold θ).mp ?_,fun h A ha xs hv => ?_⟩
  · exact fun A ha => ⟨0,fun xs hv => by simpa using h A ha xs hv⟩
  linarith only [optimal_upper (micro_protected h ha) xs hv]

end OBP.EF
