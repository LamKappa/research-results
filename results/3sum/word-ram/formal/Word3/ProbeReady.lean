import Word3.ProbeWidths

/-! Constant choices for the translation and layout overhead are made
before the number of blocks or the data. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

open Filter Topology

variable [Fact p.Prime]

structure Ready (b : Fixed p (25*m)) : Prop where
  certified : Certified p b
  batches : b.batches ≤ 2^m
  moments : 3 * overhead (25*m) ≤ (2:ℝ)^m

theorem available (hp : 4 < p) :
    ∀ᶠ m : ℕ in atTop, ∃ b : Fixed p (25*m), Ready b := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (absorb_costs p (show (0:ℝ) < 1/16000000 by norm_num))
  filter_upwards [eventually_ge_atTop (N+512)] with m hm
  obtain ⟨b,hb⟩ := fixed_block hp (show 512 ≤ 25*m by omega)
  have hs := hN (25*m) (by omega)
  rw [show (1:ℝ)/16000000 * M (25*m) = (m:ℝ) by unfold M;push_cast;ring,
    Real.rpow_natCast] at hs
  have hu : ((b.batches:ℕ):ℝ) ≤ (2:ℝ)^m := (Nat.cast_le.mpr hb.batch_bound).trans hs.2.1
  exact ⟨b,hb,by exact_mod_cast hu,hs.1⟩

omit [Fact p.Prime] in
theorem real_times {x y : ℝ} {u v : ℕ} (hy : 0 ≤ y)
    (hx : x ≤ (z:ℝ)^u) (hy' : y ≤ (z:ℝ)^v) :
    x*y ≤ (z:ℝ)^(u+v) :=
  (mul_le_mul hx hy' hy (by positivity)).trans_eq (pow_add _ _ _).symm

omit [Fact p.Prime] in
theorem cast_bound {x t : ℕ} (h : x ≤ z^t) : (x:ℝ) ≤ (z:ℝ)^t := by exact_mod_cast h

omit [Fact p.Prime] in
theorem nat_bound {x t : ℕ} (h : (x:ℝ) ≤ (z:ℝ)^t) : x ≤ z^t := by exact_mod_cast h

variable {b : Fixed p (25*m)}

theorem pass_grid (h : Grid p m a z) (hb : Ready b) :
    Fintype.card (Pass b (Fin a) (directRows p m a)) ≤ z^983202 := by
  rw [Fintype.card_prod,Fintype.card_prod,h.tag_count,Fintype.card_fun (α:=Fin a) (β:=Fin b.batches),Fintype.card_fin,
    Fintype.card_fin]
  have hh : b.batches^a ≤ z := by
    rw [h.root,pow_mul]
    exact Nat.pow_le_pow_left hb.batches _
  have hu := times (one h.origins) (times (one hh) (le_refl (z^983200)))
  rw [show (1+(1+983200):ℕ) = 983202 by decide] at hu
  exact hu

theorem inverse_grid (h : Grid p m a z) (hb : Ready b) :
    (moment (1/2) b.design)^a * (z:ℝ)^4247200 ≤ z := by
  have hi := hb.certified.design.2.1
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at hi
  have hm := hi.trans hb.moments
  have hu := pow_le_pow_left₀ (mul_nonneg (moment_nonneg (by norm_num) b.design)
    (by positivity)) hm a
  rw [mul_pow,←pow_mul,←pow_mul] at hu
  rw [h.root,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
  rwa [show 169888*(25*m)*a = m*a*4247200 by ring] at hu

omit [Fact p.Prime] in
private theorem forward_base (h : Grid p m a z) :
    ((5/2:ℝ)^(192632*(25*m)))^a ≤ (z:ℝ)^6500000 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 250 ≠ 0)).mp
  rw [←pow_mul (5/2:ℝ),h.root,Nat.cast_pow,Nat.cast_ofNat,
      ←pow_mul (_^_) 6500000,←pow_mul (2:ℝ)]
  apply (forward_rate (192632*(25*m)*a)).trans
  exact pow_le_pow_right₀ (by norm_num) (by
    rw [show 331*(192632*(25*m)*a)=1594029800*(m*a) by ring]
    rw [mul_comm (m*a)]
    exact Nat.mul_le_mul_right _ (by decide))

theorem forward_grid (h : Grid p m a z) (hb : Ready b) :
    moment 2 b.design ^ a ≤ (z:ℝ)^6500001 := by
  have hh := hb.certified.design.2.2
  rw [←mul_assoc (3:ℝ) (overhead (25*m))] at hh
  have hu := pow_le_pow_left₀ (moment_nonneg (by norm_num) b.design) hh a
  rw [mul_pow] at hu
  have hm : (3 * overhead (25*m))^a ≤ (z:ℝ) := by
    rw [h.root,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (overhead_pos _).le) hb.moments a
  rw [show 6500001 = 6500000+1 by decide,pow_succ' (z:ℝ) 6500000]
  exact hu.trans (mul_le_mul hm (forward_base h) (by positivity) (by positivity))

end Word3.Probe.Axes
