import RP.SF165.Rate.Plans

/-! Static checks independent of posterior and price. These include the
additional track inequalities (9), the corrected spend (10), and the
exceptional-row bound. No test enforces the retired J ≤ L+z/2 inequality. -/
namespace R65.Rate
open Cfg

theorem constants :
    0 < 2*K ∧ 2*K < a ∧ a < r-1 ∧ r < 2 ∧ 2 ≤ R ∧ R ≤ 21/10 ∧
    0 < b3 ∧ b3 ≤ Q ∧ 0 < doc ∧ doc ≤ rate ∧ rate ≤ due ∧ 0 ≤ ex ∧
    due+ex ≤ d ∧ d ≤ o ∧ o ≤ b ∧ o ≤ 1-Q ∧ 0 ≤ β ∧
    0 ≤ t ∧ t ≤ o ∧ 2*o ≤ C ∧ 0 < w ∧ 1-Q+K+doc ≤ C ∧
    (doc+ex) ≤ r*floorv ∧ 0 < floorv ∧ 1 ≤ vmax ∧ vmax ≤ 2 ∧
    0 ≤ portion ∧ portion ≤ 1 ∧ 0 ≤ active ∧ active ≤ d ∧ active ≤ t ∧
    active ≤ doc+ex ∧ 0 ≤ σ ∧ σ = ((tol:ℚ)+30)/scale := by
  decide +kernel

theorem trackConstants :
    due ≤ pureBase ∧ pureBase ≤ φ ∧ 1/2 ≤ φ ∧ φ ≤ a ∧
    3*φ ≥ 2*a+doc ∧ 2*φ+pureBase ≥ 2*a+doc ∧
    2*pureBase ≥ a+doc ∧ 4*pureBase ≥ 2*a+2*rate ∧
    2*due ≤ 1 ∧ K ≤ 24/100 ∧ 2*a+2*K ≤ 3 ∧
    bonusFloor ≤ a ∧ bonusFloor ≤ bonusMax ∧ bonusMax ≤ a+K ∧
    6 + R*vmax + 3*a/2 < 10 ∧ a ≤ (R-1)*(1-doc-ex) := by
  decide +kernel

def Plan.shape (P : Plan) (k : Role) :=
  -a ≤ 2*P.c ∧ P.c ≤ K ∧ 0 ≤ P.x ∧ 0 ≤ P.y ∧ 0 ≤ P.z ∧ 0 ≤ P.L ∧
  0 ≤ P.D ∧ P.D ≤ 3 ∧ 0 ≤ P.J ∧ 0 ≤ P.lam ∧ 0 ≤ P.U ∧ 0 ≤ P.ell ∧
  0 ≤ P.rho ∧ 0 ≤ P.g2 ∧ active ≤ P.x+P.y ∧ P.x+P.y ≤ o ∧
  P.c ≤ P.x+P.D ∧ 2*P.c ≤ 2*P.x+P.D ∧
  4*P.lam ≤ P.rest ∧ 3*P.L ≤ 1 ∧ 3*P.J ≤ 1 ∧ doc ≤ P.half ∧
  P.z ≤ 21/100 ∧ P.z ≤ r*floorv ∧ P.z ≤ 2*(C-2*o) ∧
  6*P.rho ≤ P.ell ∧ P.rho ≤ P.far ∧ 2*P.far ≤ P.z ∧ 3*P.far ≤ P.ell ∧
  P.z+P.U+P.ell+2*P.far ≤ 2*P.D ∧
  12*P.g1 ≤ a+P.c ∧ -12*P.g1 ≤ a+P.c ∧ 12*P.g2 ≤ a+P.c ∧
  2*P.x+P.rest+P.U+4*P.ell/3 ≤ 2*o ∧
  (k = .ordinary → P.y = 0 ∧ 0 ≤ P.c) ∧
  (k ≠ .upgrade → P.z = 0 ∧ P.ell = 0 ∧ P.rho = 0 ∧ P.far = 0 ∧
    P.L = 0 ∧ P.J = 0 ∧ P.lam = 0 ∧ P.g1 = 0 ∧ P.g2 = 0)

set_option synthInstance.maxSize 4096
instance (P : Plan) (k : Role) : Decidable (P.shape k) := by unfold Plan.shape; infer_instance

def Plan.exception (P : Plan) :=
  6+R*vmax+max (2*P.half) (max (P.half+P.J) (P.half+P.L+P.z/2)) < 10
instance (P : Plan) : Decidable P.exception := by unfold Plan.exception; infer_instance

set_option maxHeartbeats 5000000 in
theorem menu_ok (k : Role) :
    ∀ P ∈ menu k, P.shape k ∧ P.exception ∧ spend P.c ≤ bonusMax := by
  cases k <;> decide +kernel

theorem bonus_exact : ∃ P ∈ full, spend P.c = bonusMax := by decide +kernel

end R65.Rate
