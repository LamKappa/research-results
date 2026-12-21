import Word3.ProbeGrid
import Mathlib.Data.Nat.Choose.Bounds

/-! The actual prefix map supplies enough bucket capacity. All estimates
here are integer comparisons on the common rate grid. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

theorem times {x y i j : ℕ} (h : x ≤ z^i) (g : y ≤ z^j) : x*y ≤ z^(i+j) :=
  (Nat.mul_le_mul h g).trans_eq (pow_add z i j).symm

theorem power {x i : ℕ} (h : x ≤ z^i) (k : ℕ) : x^k ≤ z^(i*k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul z i k).symm

theorem one {x : ℕ} (h : x ≤ z) : x ≤ z^1 := by rwa [pow_one]

theorem relax {x i j : ℕ} (hz : 0 < z) (h : x ≤ z^i) (hle : i ≤ j) : x ≤ z^j :=
  h.trans (Nat.pow_le_pow_right hz hle)

theorem increase {x y i : ℕ} (h2 : 2 ≤ z) (h : x ≤ z^i) (g : y ≤ z^i) :
    x+y ≤ z^(i+1) := by
  rw [pow_succ']
  exact (Nat.add_le_add h g).trans (by rw [←two_mul]; exact Nat.mul_le_mul_right _ h2)

theorem Grid.enough {n m₀ : ℕ} (h : Grid p m a z) (hn : n ≤ z^Scale.reserve) (hm : m₀ ≤ z) :
    Probe.enough p m₀ n (highRows p m a) (lowRows p m a) rankOrder (cap z) := by
  have h3 : 3 ≤ z := Nat.le_trans (by decide) h.zbig
  have hc := (Nat.choose_le_pow m₀ rankOrder).trans (Nat.pow_le_pow_left hm _)
  have ht := times (times h.initial_eights h.prefix_range.2)
    (times (times (one h3) (power hn rankOrder)) hc)
  have hu := Nat.pow_le_pow_left h.prefix_range.1 rankOrder
  rw [←pow_mul,←pow_mul] at hu
  unfold Probe.enough Rank.initialB cap
  refine ht.trans (le_trans ?_ (Nat.mul_le_mul_left _ hu))
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right h.pos (by decide +kernel)

theorem Grid.word_count (h : Grid p m a z) :
    2^(4*Fintype.card (Groups (25*m))*Fintype.card (Fin a)) = z^19263200 := by
  rw [Fintype.card_fin,Fintype.card_fin,h.root,←pow_mul]
  congr 1
  ring

theorem Grid.tag_count (h : Grid p m a z) :
    Fintype.card (Fin a → Orbit.Tag (25*m)) = z^983200 := by
  rw [Fintype.card_fun,binary_card,Fintype.card_fin,h.root,←pow_mul,←pow_mul]
  congr 1
  ring

theorem Grid.direct_count [NeZero p] (h : Grid p m a z) :
    Fintype.card (Direct p (directRows p m a)) ≤ z^2763201 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
  exact h.direct_range.2

theorem Grid.band_size [NeZero p] (h : Grid p m a z) :
    Fintype.card (BandAll p (25*m) a) ≤ z^4563202 := by
  rw [←Fintype.card_congr (bandMap p m a).toEquiv,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  have he := h.dimensions.2.2.2.1
  rw [show Scale.D+2=4563202 by decide] at he
  exact he

theorem Grid.ell_pow (h : Grid p m a z) : 2^ell p (directRows p m a) ≤ z^2763201 :=
  h.direct_range.1.trans h.direct_range.2

theorem Grid.origins (h : Grid p m a z) : Fintype.card (Origin (directRows p m a)) ≤ z := by
  rw [binary_card,h.root]
  exact Nat.pow_le_pow_right (by decide) h.rows.1

theorem Grid.ell_bound (h : Grid p m a z) : ell p (directRows p m a) + 1 ≤ z^2 := by
  have ht := h.block_length
  unfold bitsPer at ht
  have hz := h.floor_size
  have hh := h.zbig
  apply Nat.le_trans (Nat.succ_le_succ ht)
  rw [sq]
  have he : m*a*2763201 + 1 ≤ (m*a+1)*2763201 := by omega
  exact he.trans (Nat.mul_le_mul hz (by omega))

variable [NeZero p]

theorem Grid.match_size (h : Grid p m a z) :
    matchBudget p (directRows p m a) (Groups (25*m)) (Fin a)
      (TagSpace p (25*m)) (DirectEnd p (25*m)) (p^rankOrder+cap z) ≤ z^31016808 := by
  have ht := times (times (times h.direct_count h.ell_pow)
    (times h.word_count.le h.band_size)) (times h.bucket_cap h.bucket_cap)
  rw [show (2763201+2763201+(19263200+4563202)+(832002+832002):ℕ) = 31016808 by decide] at ht
  unfold matchBudget
  rw [mul_assoc (_ * _) (2 ^ (4*_ * _))]
  exact ht

theorem Grid.initial_size (h : Grid p m a z) :
    unitBound p (directRows p m a) (Groups (25*m)) (Fin a)
      (TagSpace p (25*m)) (DirectEnd p (25*m)) (p^rankOrder+cap z) ≤ z^31848810 := by
  have he := times h.match_size h.bucket_cap
  rw [show (31016808+832002:ℕ) = 31848810 by decide] at he
  unfold matchBudget at he
  unfold unitBound
  rw [mul_assoc (_ * _ * _ * _) (_ * _) (p^rankOrder + cap z),←pow_two,←pow_succ] at he
  exact he

end Word3.Probe.Axes
