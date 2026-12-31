import DD.Block.Branch
namespace DD.Block
open KSum Finset Budget Twig
noncomputable section
variable {V : Type} {X : Branch V} {a x y : ℝ} {k : ℕ}

def Band (a : ℝ) (X : Branch V) := 9/10*a ≤ X.w ∧ X.w ≤ 11/10*a

def Track (a : ℝ) (k : ℕ) (x : ℝ) :=
  (99/100:ℝ)^k*a ≤ x ∧ x ≤ (101/100:ℝ)^k*a

theorem selfTrack (a : ℝ) : Track a 0 a := by simp [Track]

theorem Track.next (p : Track a k x) (q : 99/100*x ≤ y ∧ y ≤ 101/100*x) :
    Track a (k+1) y := by
  rw [Track,pow_succ,pow_succ]
  constructor <;>
    linarith only [mul_le_mul_of_nonneg_left p.1 (by norm_num : (0:ℝ)≤99/100),
      mul_le_mul_of_nonneg_left p.2 (by norm_num : (0:ℝ)≤101/100),q.1,q.2]

theorem Track.restrict (x : Track a k X.w) (h : k ≤ 9) (u : 0 ≤ a) : Band a X := by
  have p : (9:ℝ)/10 ≤ (99/100:ℝ)^k :=
    le_trans (by norm_num : (9:ℝ)/10 ≤ (99/100:ℝ)^9)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
  have q : (101/100:ℝ)^k ≤ 11/10 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤101/100) h).trans (by norm_num)
  exact ⟨(mul_le_mul_of_nonneg_right p u).trans x.1,
    x.2.trans (mul_le_mul_of_nonneg_right q u)⟩

theorem arithmetic (j : |x-2*y| ≤ y/50) (i : 9/10*a ≤ y) (u : y ≤ 11/10*a) :
    87/100*a ≤ x-y ∧ x ≤ 223/100*a ∧ 0 ≤ a := by
  obtain ⟨l,r⟩ := abs_le.mp j
  constructor <;> first | constructor <;> linarith | linarith

end
end DD.Block
