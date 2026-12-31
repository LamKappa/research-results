import RP.SF165.Rate.Permission
namespace R65.Ledger
noncomputable section
open Cfg Rate

def offPlan := {Rate.idle with x := Cfg.d}

structure Limits (P : Plan) : Prop where
  lower : -a ≤ 2*P.c
  upper : P.c ≤ K
  x : 0 ≤ P.x
  y : 0 ≤ P.y
  z : 0 ≤ P.z
  L : 0 ≤ P.L
  D : 0 ≤ P.D
  Dmax : P.D ≤ 3
  J : 0 ≤ P.J
  lam : 0 ≤ P.lam
  U : 0 ≤ P.U
  ell : 0 ≤ P.ell
  rho : 0 ≤ P.rho
  g2 : 0 ≤ P.g2
  active_min : active ≤ P.x+P.y
  total : P.x+P.y ≤ o
  once : P.c ≤ P.x+P.D
  twice : 2*P.c ≤ 2*P.x+P.D
  four : 4*P.lam ≤ P.rest
  Lmax : 3*P.L ≤ 1
  Jmax : 3*P.J ≤ 1
  half_min : doc ≤ P.half
  zmax : P.z ≤ 21/100
  sponsor : P.z ≤ r*floorv
  z_reserved : P.z ≤ 2*(C-2*o)
  six : 6*P.rho ≤ P.ell
  le_far : P.rho ≤ P.far
  far_edge : 2*P.far ≤ P.z
  far_ell : 3*P.far ≤ P.ell
  reserve : P.z+P.U+P.ell+2*P.far ≤ 2*P.D
  positive : 12*P.g1 ≤ a+P.c
  negative : -12*P.g1 ≤ a+P.c
  second : 12*P.g2 ≤ a+P.c
  width : 2*P.x+P.rest+P.U+4*P.ell/3 ≤ 2*o

variable {P : Plan} {k : Role}

theorem limits (hp : Permits k P) : Limits P := by
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,_,_⟩ := hp.shape
  exact ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33⟩

theorem off_limits : Limits offPlan := by
  constructor <;> decide +kernel

namespace Limits
variable (hp : Limits P)
include hp

theorem rest : 0 ≤ P.rest := by linarith only [hp.lam,hp.four]
theorem rest_bound : P.z+P.U+P.ell ≤ P.y := by
  have he := hp.rest
  unfold Plan.rest at he
  linarith only [he]
theorem z_sub : P.z ≤ P.y := by linarith only [hp.rest_bound,hp.U,hp.ell]
theorem low : 0 ≤ P.half := (show 0 ≤ doc by decide +kernel).trans hp.half_min
theorem cap : P.x ≤ o := by linarith only [hp.y,hp.total]
theorem time : P.y ≤ o := by linarith only [hp.x,hp.total]
theorem far : 0 ≤ P.far := hp.rho.trans hp.le_far
theorem paid : (P.z+P.U+P.ell)/2+P.far ≤ P.D := by linarith only [hp.reserve]
end Limits
end
end R65.Ledger
