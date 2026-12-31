import DD.Tile.Solo
namespace DD.Tile.Signal
noncomputable section
open Term Page Kind
variable {s : ℕ → ℝ} {b : Geo} {a : Job} {f : Bool}

theorem cashback (m : b.Legal) (p : ℝ) (hp : 0 ≤ p) : 0 ≤ Job.returnDue b p := by
  rw [Job.returnDue,sub_nonneg,Job.keep]
  exact le_min (max_le hp (sub_le_self _ m.z0))
    (max_le_max le_rfl (by linarith [le_max_left p (min b.x b.H)]))

namespace State
variable (h : State a b f s)
include h

theorem endValues :
    eval s (near a) = a.earlyEnd b ∧ eval s (far a) = a.lateEnd b := by
  rw [near,far,ev_sub,ev_sub,h.toRead.et,h.entries.2.2.2,h.entries.2.2.1]
  exact ⟨rfl,rfl⟩

theorem income (m : Solo a b f) : (incomeRows a).Live s := by
  have leg := m.toMeasured.toLegal
  have x0 := leg.x0
  have xt : b.x ≤ b.t := le_add_of_nonneg_right m.z0
  have t0 := x0.trans xt
  have z0 := m.z0
  have tmax := (min_le_left b.x b.H).trans xt
  have uu := m.mono
  obtain ⟨n0,nt,h0,ht⟩ := m.toMeasured.endRange
  have ux (p : ℝ) (p0 : 0 ≤ p) (pt : p ≤ b.t) :
      max p (min b.x b.H) ≤ b.t ∧ max 0 (max p (min b.x b.H)-b.z) ≤ b.t ∧
      0 ≤ Job.keep b p ∧ max 0 (p-b.z) ≤ b.t := by
    have q := max_le pt tmax
    exact ⟨q,max_le t0 ((sub_le_self _ z0).trans q),le_min p0 (le_max_left ..),
      max_le t0 ((sub_le_self _ z0).trans pt)⟩
  obtain ⟨l1,l2,l3,l4⟩ := ux _ n0 nt
  obtain ⟨r1,r2,r3,r4⟩ := ux _ h0 ht
  have cb := le_min (cashback leg _ n0) (cashback leg _ h0)
  have last : max 0 (Job.keep b (a.earlyEnd b)-b.W) ≤ b.t :=
    max_le t0 ((sub_le_self _ leg.W0).trans ((min_le_left ..).trans nt))
  rw [incomeRows,put_live];intro _
  simp only [join_live,small_live,cap_live,pos_live,ev_sub,h.endValues.1,h.endValues.2,
    h.toRead.et,h.zE,h.xE,h.toRead.eH,h.toRead.eW,
    h.m33 uu,h.m34 uu,h.m35 uu,h.m36 uu,h.m37 uu,h.m38 uu,h.m39 uu,h.m40 uu,
    h.m41 uu,h.m42 uu,h.m44 uu]
  have nn := le_min x0 leg.H0
  simp only [Job.returnDue,Job.keep] at l3 r3 cb last ⊢
  simp only [l1,l2,l3,l4,r1,r2,r3,r4,cb,last,nn,and_self]

theorem income_value (u : a.unary) :
    eval s (ce • atom 42 + ce3 • atom 44) = a.arrears b := by
  have eq : (ce:ℝ) = Price.e := change_units.2.2.2.2.2.2.2.2.2.2.1
  have eq' : (ce3:ℝ) = Price.e₃ := change_units.2.2.2.2.2.2.2.2.2.2.2.1
  rw [ev_add,ev_scale,ev_scale,h.m42 u,h.m44 u,eq,eq'];rfl
end State
end
end DD.Tile.Signal
