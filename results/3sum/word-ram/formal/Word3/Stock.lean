import Word3.Occupancy
import Word3.Delivered
import Word3.OrbitResult

/-! One choice of all the finite data is made before the size and the
instance. The hidden maps have finite domains. Parameters that depend on
the instance size, in particular the tail shifts, are not fields here. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Scale
open Wiring Filter

def epsilon : ℝ := 1/16000000

structure Stock (κ p m a : ℕ) [Fact p.Prime] where
  cfg : Settings κ p m a
  block : Orbit.Fixed p (25*m)
  valid : Orbit.Certified p block
  rates : Orbit.Rates epsilon block
  serial : Orbit.Serial p block
  data : Matrices p (25*m) a
  conforms : Works serial data
  digit : Banks.Map (Dims.digitKernel p (25*m))
  prime : Banks.Map (Transform.primeAxis p)

theorem stock_for_prime (prices : Geom.AdmitsPrices ℚ) (κ p : ℕ) [Fact p.Prime]
    (hκ : 0 < κ) (hb : 4*base κ < p) (hp : 512 ≤ p) :
    ∃ m a, Nonempty (Stock κ p m a) := by
  have hp4 : 4 < p := by omega
  have he : 0 < epsilon := by unfold epsilon; norm_num
  obtain ⟨t,ht⟩ := eventually_atTop.1 (Orbit.eventual_rates he hp4)
  let m := 1+t+Dims.loss p
  obtain ⟨b,v,r⟩ := ht (25*m) (by unfold m;omega)
  obtain ⟨L,a,ha,P,hP⟩ := build prices hp4 b v
  obtain ⟨D⟩ := Dims.digit_map p (25*m)
  obtain ⟨U⟩ := Banks.exists_prime_map p
  have cfg : Settings κ p m a := ⟨hκ,hb,hp,by unfold m;omega,by unfold m;omega,ha⟩
  exact ⟨m,a,⟨⟨cfg,b,v,r,L,P,hP,D,U⟩⟩⟩

theorem choose_stock (prices : Geom.AdmitsPrices ℚ) {κ : ℕ} (hκ : 0 < κ) :
    ∃ p, ∃ _ : Fact (Nat.Prime p), ∃ m a, Nonempty (Stock κ p m a) := by
  obtain ⟨p,hp,hb,hs⟩ := prime κ
  let inst : Fact (Nat.Prime p) := ⟨hp⟩
  exact ⟨p,inst,stock_for_prime prices κ p hκ hb hs⟩

variable {κ p m a : ℕ} [Fact p.Prime]

theorem Stock.batch_cost (T : Stock κ p m a) : T.block.batches ≤ 2^m := by
  have h := T.rates.batches
  rw [show epsilon * Orbit.M (25*m) = m by unfold epsilon Orbit.M; push_cast; ring,
    Real.rpow_natCast] at h
  exact_mod_cast h

theorem Stock.all_translations (T : Stock κ p m a) (v : ℕ) :
    Fintype.card (Blocks.Pos v a → Fin T.block.batches) ≤ root m a v := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rw [root_eq, Nat.mul_comm a v, pow_mul 2 m]
  exact Nat.pow_le_pow_left T.batch_cost _

end Word3.Scale
