import RP.SF165.Rate.Bounds

/-! Binding the public constants and finite axes to p3.params in the original units.
Here the repeated d and o constraints are the long-idle and extension fields.
The two legacy bias parameters and the short-idle premium are identically zero. -/
namespace R65.Rate
open Cfg

theorem p3_parameters :
    scale = 10^6 * 2^28 ∧ tol = 805306 ∧
    a = grid 175110111625216 ∧ w = grid 71067481669632 ∧
    r = grid 444609645772800 ∧ R = grid 550829555712000 ∧
    K = grid 54368756243957 ∧ Q = grid 121957969076122 ∧
    d = grid 82970759411496 ∧ o = grid 110260087287818 ∧
    doc = grid 21474836480000 ∧ due = grid 51002736640000 ∧
    ex = grid 29259464704000 ∧ rate = grid 36507222016000 ∧
    active = grid 20132659200000 ∧ t = grid 63853036473301 ∧
    b3 = grid 105923963794836 ∧ φ = grid 134217728000000 ∧
    portion = grid 124822487040000 ∧ vmax = grid 348966092800000 ∧
    floorv = grid 30682172620800 ∧ 2*doc = grid 42949672960000 ∧
    bonusFloor = grid 144955146240000 ∧
    σ = grid 805336 ∧ (1-b3-1/100000) = b ∧ (1-Q-o) = β := by
  decide +kernel

theorem p3_axes :
    [knot 0,knot 1,knot 2,knot 3,knot 4] =
      [0,grid 59055800320000,grid 104689827840000,grid 127506841600000,grid 268435456000000] ∧
    [fee 0,fee 1,fee 2,fee 3,fee 4] =
      [0,grid 29035819055692,grid 93138480538813,grid 121957969076122,grid 121957969076122] ∧
    (menu .ordinary).length = 25 ∧ (menu .anchored).length = 26 ∧
    (menu .upgrade).length = 57 ∧ postPairs.length = 45 ∧ checks.length = 6 := by
  decide +kernel

theorem p3_eligibility :
    (r*floorv-doc-ex) = 31509/100000000 ∧
    doc ≤ rate ∧ rate ≤ due ∧ 2*due ≤ 1 ∧ K ≤ 24/100 ∧
    doc+ex ≤ d ∧ due+ex ≤ d ∧ 1/2 ≤ φ ∧
    2*a ≤ 3*φ ∧ 2*a ≥ 3*due ∧ 3*φ ≥ 2*a+doc ∧ 6*φ ≥ 4*a+3*doc ∧
    a ≥ 3*doc ∧ a ≥ 3*rate ∧
    doc+ex ≤ o ∧ o ≤ 1-Q ∧ b3 ≤ Q ∧ o ≤ b ∧
    0 < floorv ∧ 0 < d ∧ 0 < Q ∧ 0 < o ∧
    2*o ≤ C ∧ 1 ≤ C ∧ 1-Q+K+doc ≤ C := by decide +kernel

end R65.Rate
