import DD.Block.Branch
import DD.Weave.Closure
import DD.Weave.Signed
/-! The debt of an unfinished prefix. The root has no pending regular
prefix. A leaf or cherry may leave its own two-length charge. -/
namespace DD.Block
open Price Weave KSum Early Budget Twig
noncomputable section

def penny : ℝ := 1/100000000000
def cushion (k : ℕ) (r : ℝ) := (3*k+2:ℝ) * penny * r
def pending {V : Type} (X : Branch V) (k : ℕ) :=
  if k = 0 ∧ Late.inner X.t ∧ ¬Late.cherry X.t then 0 else cushion k X.length

theorem penny_pos : 0 < penny := by norm_num [penny]

theorem residual {k : ℕ} {x y : ℝ} (b : k ≤ 9) (nx : 0 ≤ x) (d : y ≤ 101/100*x) :
    cushion k y + penny*x ≤ cushion (k+1) x := by
  have r : (k:ℝ) ≤ 9 := by exact_mod_cast b
  have m : 0 ≤ (3*k+2:ℝ)*penny := mul_nonneg (by positivity) penny_pos.le
  have e := mul_le_mul_of_nonneg_left d m
  have u : ((3*k+2:ℝ)*penny * (101/100) + penny) ≤ (3*((k:ℝ)+1)+2)*penny := by
    unfold penny;linarith
  unfold cushion
  push_cast
  linarith only [e,mul_le_mul_of_nonneg_right u nx]

theorem paid10 {r x : ℝ} (nx : 0 ≤ x) (l : r ≤ 4*x) :
    cushion 10 r ≤ x/1000000 := by
  norm_num [cushion,penny];linarith

theorem dominant {x y w m o : ℝ} (l : 0 ≤ x) (d : x ≤ y) (g : 0 ≤ m)
    (oo : 0 ≤ o) (w0 : w ≤ x+o) :
    30*penny*x+30*penny*(y+m)+penny*w ≤
    Price.margin*(y/600)+m/20+9/10000*o := by
  unfold penny Price.margin;linarith

variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {c : Site V} {p R w L : ℝ} {n : Note} {X : Branch V} {k : ℕ}

omit [DecidableEq V] in
theorem debt_limit (X : Branch V) (k : ℕ) (nx : 0 ≤ X.length) :
    pending X k ≤ cushion k X.length := by
  rw [pending,cushion];split
  · exact mul_nonneg (mul_nonneg (by positivity) penny_pos.le) nx
  · exact le_rfl

omit [DecidableEq V] in
theorem amount (b : k ≤ 9) (nx : 0 ≤ X.length) :
    pending X k ≤ 30*penny*X.length := by
  apply (debt_limit _ _ nx).trans
  apply mul_le_mul_of_nonneg_right _ nx
  have u : (k:ℝ) ≤ 9 := by exact_mod_cast b
  exact mul_le_mul_of_nonneg_right (by linarith) penny_pos.le

def gap (A : World V ι) (p : ℝ) (X : Branch V) (L : ℝ) (n : Note) :=
  decideAt A (Weave.table A) p X.t X.w L - allowance A p X.t X.w L n - penny*X.cost

theorem leaf_gap (A : World V ι) (p : ℝ) (i : V) (w L : ℝ) (n : Note) (x : 0 ≤ w) :
    gap A p ⟨.tip i,w⟩ L n = -penny*w := by
  simp [gap,decideAt,tip_price _ _ _ w L n x,Branch.cost,BTree.cost]

theorem band_zero (m : A.Region X.t) (w : 0 ≤ X.w) :
    0 ≤ X.length := add_nonneg w (BTree.near_nonneg _ m.legal)

end
end DD.Block
