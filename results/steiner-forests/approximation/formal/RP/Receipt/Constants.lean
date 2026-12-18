import RP.Exact.Constants
/-! Exact rationals for the simultaneous subrow purchase. -/
namespace Rates

def r : ℚ := 3377/2000
def z : ℚ := 40347/50000
def p : ℚ := 25337/50000
def J : ℚ := 85563049/100000000
def k : ℚ := 872119591/2500000000
def W : ℚ := 361030409/1250000000
def C := W+p
def ω : ℚ := 119/1000
def θ := ω
def Q : ℚ := 49/250
def β := 1-Q-θ
def h : ℚ := 71/1000
def γ : ℚ := 3/100
def ψ : ℚ := 23/100
def b₀ : ℚ := 586/1000
def b₂ : ℚ := 171/1000
def b₃ : ℚ := 79/1000
def b₄ : ℚ := 164/1000
def χ : ℚ := 1/10000
def ε : ℚ := 1/1000000000000
def N := max ((k+ω*p)/2) (k/3+ω*p)
def N₅ := 2*(k+ω*p)/5

inductive Plan | left | mid | right
  deriving DecidableEq,Repr
def Plan.a : Plan → ℚ
 | .left => 7/100
 | .mid => 4/100
 | .right => 0
def Plan.b : Plan → ℚ
 | .left => 0
 | .mid => 132/1000
 | .right => 272/1000
def Plan.c : Plan → ℚ
 | .left => 98/1000
 | .mid => 873/10000
 | .right => 477/10000
def plans : List Plan := [.left,.mid,.right]
theorem plans_mem (t : Plan) : t ∈ plans := by cases t <;> simp [plans]

def P (D : ℚ) : ℚ := 3*h*D
def R (D : ℚ) : ℚ := 4*γ*D
def Plan.charge (t : Plan) (D : ℚ) := (4*t.a+t.b)*D
def Plan.load (t : Plan) (D : ℚ) := t.c+t.charge D
def Plan.low (t : Plan) (D : ℚ) := 2*t.c/3+t.charge D
def largest (f : Plan → ℚ) := max (f .left) (max (f .mid) (f .right))
def M (D : ℚ) := max (max (P D) (R D)) (largest fun t => t.load D)
def U (D : ℚ) := max (max (P D) (R D)) (largest fun t => t.low D)
def offer (s : ℚ) : ℚ := min p (max 0 ((s-605/1000)/(472/1000)))
def u (s : ℚ) : ℚ := min p (max 0 ((s-634/1000)/(417/1000)))
def cutoff : ℚ := 634/1000+(417/1000)*p
def scaleFloor (s t : ℚ) := max (s-p) (min s (max (cutoff-p) ((634/1000-583/1000*t)/(417/1000))))
def rho (q m : ℕ) : ℚ := (1-ψ)/((q:ℚ)-2*m)+ψ/3
def gain (s a : ℚ) := max 0 (a-χ)*s

theorem J_eq : J=p*r := by norm_num [J,p,r]
theorem k_eq : k=1-z*z := by norm_num [k,z]
theorem W_eq : W=2*z*z-2*p := by norm_num [W,z,p]
theorem C_eq : C=2*z*z-p := by norm_num [C,W,z,p]
theorem ppos : 0<p := by norm_num [p]
theorem Jpos : 0<J := by norm_num [J]
theorem Jone : J ≤ 1 := by norm_num [J]
theorem kpos : 0<k := by norm_num [k]
theorem Qpos : 0<Q := by norm_num [Q]
theorem ωpos : 0<ω := by norm_num [ω]
theorem hpos : 0<h := by norm_num [h]
theorem γpos : 0<γ := by norm_num [γ]
theorem apos (t : Plan) : 0 ≤ t.a := by cases t <;> norm_num [Plan.a]
theorem bpos (t : Plan) : 0 ≤ t.b := by cases t <;> norm_num [Plan.b]
theorem cpos (t : Plan) : 0 ≤ t.c := by cases t <;> norm_num [Plan.c]
theorem extra :
    k < J-p ∧ 0 < W ∧ k < W+ω*p ∧ J < min 1 (2*p) ∧ W+C ≥ J ∧
    C ≥ M p ∧ W+2*C-J ≥ 4*M p ∧ (b₀-ω-χ)*J ≥ k ∧
    (1-Q)*p ≥ J*(b₂/2+b₃+b₄) ∧ b₀+b₂+b₃+b₄=1 ∧ Q+θ+β=1 := by
  decide +kernel
end Rates
