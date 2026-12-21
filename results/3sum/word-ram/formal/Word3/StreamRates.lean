import Word3.StreamResult
import Word3.ReadTable

/-!
The chosen prime and outer depth. Only the actual interpolation width
2p-1 is used on the tail. The shared-rank term and the retained compact
term are bounded separately. Rates are per dense invocation.
-/

set_option maxRecDepth 8000
set_option synthInstance.maxSize 4096
namespace Word3.Stream.Rates
open Word3.Ram Word3.Kron Word3.Transform Word3.Wiring

variable {κ p m k v n i j a b c o : ℕ}

abbrev Freq (p m k v : ℕ) := (width p)^(Scale.tail p m k v)
abbrev Limit (p m k : ℕ) :=
  Core.compact (16*(25*m)) (Dims.extra p (25*m)) ^ k

theorem freq_size [Fact p.Prime] (cfg : Scale.Settings κ p m k) (v : ℕ) :
    Freq p m k v ≤ Scale.root m k v ^ 6227202 := by
  have h₁ := (cfg.systems v).2.1
  have h₂ := (Scale.axis cfg.block Scale.Y k v).2
  have h₃ := (width_lt p).2
  apply (Nat.pow_le_pow_left h₃.le (Scale.tail p m k v)).trans
  rw [Nat.mul_pow]
  have he : 6227202 = 1+(Scale.Y+1) := by decide
  rw [he,Nat.pow_add _ 1,Nat.pow_one]
  exact Nat.mul_le_mul h₁ h₂

theorem main_card (cfg : Scale.Settings κ p m k) (v : ℕ) :
    Limit p m k ^ v ≤ Scale.root m k v ^ 20246409 := by
  rw [Limit,← Nat.pow_mul]
  exact Scale.compact_size cfg v

theorem limit_pos (p m k : ℕ) : 1 ≤ Limit p m k :=
  Nat.one_le_pow _ _ (Nat.pow_pos (by decide))

private theorem mergeRate {x y z s t u : ℕ} (h : s+t = u) (hx : x ≤ z^s) (hy : y ≤ z^t) :
    x*y ≤ z^u := by rw [← h,pow_add]; exact Nat.mul_le_mul hx hy

private theorem relax {x z t u : ℕ} (hz : 0 < z) (h : x ≤ z^t) (ht : t ≤ u) :
    x ≤ z^u := h.trans (Nat.pow_le_pow_right hz ht)

private theorem fitsLength {x z n l t : ℕ} (h : Scale.Fits l n z)
    (hx : x ≤ z^t) (ht : t ≤ Scale.reserve-1) : x ≤ n+2 :=
  (relax (Nat.zero_lt_of_lt h.positive) hx ht).trans (h.large.trans (by omega))

theorem time_volume [Fact p.Prime] (cfg : Scale.Settings κ p m k) (v : ℕ) :
    Freq p m k v * Rad p (25*m) k ^ v ≤ Scale.root m k v ^ 26606428 := by
  exact mergeRate (by decide : 6227202+20379226 = 26606428)
    (freq_size cfg v) (Scale.product_size cfg v)

private theorem combineSpace {r f a z t : ℕ}
    (hr : r ≤ z^t) (hf : f*a ≤ z^t) (hz : 0 < z) :
    97+3*r+15*f*a ≤ 115*z^t := by
  rw [Nat.mul_assoc 15]
  have h := Nat.one_le_pow t z hz
  omega

theorem space_volume [Fact p.Prime] (cfg : Scale.Settings κ p m k)
    (T : Pipeline i j a b c o (Rad p (25*m) k) p (width p))
    (ha : a ≤ Limit p m k) (hb : b ≤ Limit p m k) (hc : c ≤ Limit p m k) (v : ℕ) :
    pipelineSpace i j a b c o (Rad p (25*m) k) v p (width p) (Scale.tail p m k v) ≤
      115 * Scale.root m k v ^ 26473611 := by
  have hs := T.space_main (limit_pos _ _ _) ha hb hc v (Scale.tail p m k v)
  have hpos : 0 < Scale.root m k v := Nat.pow_pos (Nat.pow_pos (by decide))
  have h₁ := relax hpos (Scale.product_size cfg v) (by decide : 20379226 ≤ 26473611)
  have h₂ := mergeRate (by decide : 6227202+20246409 = 26473611)
    (freq_size cfg v) (main_card cfg v)
  exact hs.trans (combineSpace h₁ h₂ hpos)

theorem steps_volume [Fact p.Prime] (cfg : Scale.Settings κ p m k)
    (T : Pipeline i j a b c o (Rad p (25*m) k) p (width p))
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (v : ℕ) :
    T.budget v (Scale.tail p m k v) ≤
      (3*programFactor a b c (Rad p (25*m) k) (width p)) * Scale.root m k v ^ 26606429 := by
  have hp := cfg.psize
  have hZ := (width_lt p).1
  have hR := radix_lower cfg.chosen p (k := 25*m)
  apply (T.budget_bound ha hb hc hR (by omega) hi hj ho v (Scale.tail p m k v)).trans
  have hroot : 0 < Scale.root m k v := Nat.pow_pos (Nat.pow_pos (by decide))
  have hbase : 1 < Scale.unit m k :=
    Nat.one_lt_pow (Nat.mul_ne_zero cfg.mpos.ne' cfg.chosen.ne') (by decide)
  have hd : v ≤ Scale.root m k v := fit_depth hbase v
  have he : Scale.tail p m k v ≤ Scale.root m k v :=
    Nat.lt_two_pow_self.le.trans (cfg.systems v).2.1
  have htot := Nat.mul_le_mul (by omega : v+Scale.tail p m k v+1 ≤ 3*Scale.root m k v)
    (time_volume cfg v)
  apply (Nat.mul_le_mul_left _ htot).trans
  rw [show 26606429 = 26606428+1 by decide, Nat.pow_succ']
  ring_nf
  exact le_rfl

theorem freq_word [Fact p.Prime] (cfg : Scale.Settings κ p m k)
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) :
    Freq p m k v ≤ (n+2)^1 := by
  rw [pow_one]
  exact fitsLength hv (freq_size cfg v) (by decide)

end Word3.Stream.Rates
