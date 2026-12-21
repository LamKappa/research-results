import Word3.PanelRun

/-! Clock bounds retain the same partial depth for the group count,
tape loader, transforms and inverse maps. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel.Engine
open Probe Probe.Axes Stream.Rates Wiring Transform
variable {κ p m k v e z n N : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
    (E : Engine T)

def factor := costFactor p m k E.a E.b E.c + 6554

theorem size (he : e ≤ tailRows p m (k*v))
    (hn : n ≤ Scale.root m k v ^ Scale.reserve) (hN : N ≤ 2*n) :
    E.capacity v e + 2*N ≤ 119 * Scale.root m k v ^ 26473611 := by
  have hz : 0 < (Scale.root m k v) := Nat.pow_pos (Nat.pow_pos (by decide))
  have h₀ := Nat.one_le_pow 26473611 (Scale.root m k v) hz
  have h₁ := relax hz (Scale.product_size T.cfg v) (by decide : 20379226 ≤ 26473611)
  have hw : 0 < width p := (NeZero.pos p).trans_le (width_lt p).1
  have h₂ : width p^e * Limit p m k ^ v ≤ (Scale.root m k v)^26473611 :=
    Budget.norm (times ((Nat.pow_le_pow_right hw he).trans (freq_size T.cfg v))
      (main_card T.cfg v)) (by decide)
  have h₃ : n ≤ (Scale.root m k v)^26473611 := relax hz hn (by decide)
  have h₄ : E.capacity v e ≤ fineSpace p m k v e := volume_fine T.toStock E.alpha v e
  rw [fineSpace,mul_assoc 15] at h₄
  omega

omit [Fact p.Prime] in
theorem scale_work {n v e N a g r t u : ℕ} (ht : g * (r*t) ≤ z^29369632)
    (hv : v+e+1 ≤ 3*z) (hn : g*n ≤ z^29369633) (hN : N ≤ 2*n) (hu : u = a) :
    g * (32*(u*r*t*(v+e+1)+158*N)) ≤ (96*a+10112)*z^29369633 := by
  have big := Nat.mul_le_mul ht hv
  have small := (Nat.mul_le_mul_left g hN).trans_eq (mul_left_comm g 2 n)
  have low := small.trans (Nat.mul_le_mul_left _ hn)
  subst u
  calc
    _ = 32*a*(g*(r*t)*(v+e+1)) + 5056*(g*N) := by ring
    _ ≤ 32*a*(z^29369632*(3*z)) + 5056*(2*z^29369633) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ big) (Nat.mul_le_mul_left _ low)
    _ = _ := by
      rw [show z^29369632*(3*z) = 3*z^29369633 by
        rw [mul_left_comm,←pow_succ]]
      generalize z^29369633 = x
      ring

theorem per_round (h : Grid p m (k*v) (Scale.root m k v)) (he : e ≤ tailRows p m (k*v))
    (hn : n ≤ Scale.root m k v ^ Scale.reserve) (hN : N ≤ 2*n) :
    Budget.groups p m (k*v) T.block.batches e * E.ticks v e N ≤
      (96*E.factor+10112) * Scale.root m k v ^ 29369633 := by
  have hd : v ≤ m*(k*v) := (Nat.le_mul_of_pos_left v T.cfg.chosen).trans
    (Nat.le_mul_of_pos_left _ T.cfg.mpos)
  have hs := h.rows.2.2
  have hf := h.floor_size
  have ht := Budget.core_bound T.cfg h T.ready.batches he
  have hg := times (Budget.group_bound (e:=e) h T.ready.batches) hn
  exact scale_work ht (by omega) (relax h.pos hg (by decide)) hN rfl

end Word3.Panel.Engine
