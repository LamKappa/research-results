import Word3.Powers

/-! A common bound for the three prefix buckets used by the correction
program. Coordinates need not be uniformly distributed. -/
namespace Word3.Scale
variable {p m a n v κ d h l t X q k z u N : ℕ}

def trigger (κ p m a : ℕ) :=
  max (cutoff κ m a) ((p^order)^reserve)

theorem big_enough (cfg : Settings κ p m a) (hn : trigger κ p m a ≤ n) :
    p^order ≤ root m a (outer m a n) := by
  obtain ⟨hc,hp⟩ := max_le_iff.mp hn
  have h := large_fit cfg hc
  exact (Nat.pow_le_pow_iff_left (by decide : reserve ≠ 0)).mp (hp.trans h.enough)

theorem sep_le (hn : 1 < n) (h : Fits u n z) (hpow : (d+1).choose order ≤ n)
    (hpref : p^(l+t) ≤ n) (heig : 8^(l+t) ≤ n) :
    8^(l+t)*p^(l+t)*Rank.initialB n (d+1) order ≤ (z^2*n)^order := by
  have nh := Nat.zero_lt_of_lt hn
  have zn := Nat.zero_lt_of_lt h.positive
  have C : 3 ≤ n^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hn _)
  have hh : n^5 ≤ z^(2*order) := by
    have p := Nat.pow_le_pow_left h.enough 5
    rw [← pow_mul] at p
    exact p.trans (Nat.pow_le_pow_right zn (by decide))
  unfold Rank.initialB
  calc
    _ ≤ n*n*(n^2*n^order*n) :=
      Nat.mul_le_mul (Nat.mul_le_mul heig hpref) (Nat.mul_le_mul (Nat.mul_le_mul_right _ C) hpow)
    _ = n^5*n^order := by
      rw [pow_succ n 4,pow_succ n 3,pow_succ n 2]
      ac_rfl
    _ ≤ z^(2*order)*n^order := Nat.mul_le_mul_right _ hh
    _ = _ := by rw [mul_pow,pow_mul z 2]

theorem repartition {a b c d : ℕ} (z : ℕ) (e : a+b=c+d) : z^a*z^b = z^c*z^d := by
  rw [←pow_add,←pow_add,e]

theorem divide_cost {a b g y V : ℕ} (hz : 0 < z)
    (hv : z^b ≤ V) (hh : y*V ≤ z^g*n) (hn : n ≤ z^reserve)
    (he : g+reserve = a+b) : y ≤ z^a := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hz (n:=b))
  exact (Nat.mul_le_mul_left y hv).trans (hh.trans
    ((Nat.mul_le_mul_left _ hn).trans_eq (repartition z he)))

theorem short_bucket {b : ℕ} (hs : Fits u n z) (hb : p^order ≤ z)
    (hp : z^15168000 ≤ p^(l+t)) (cap : 8^(l+t)*p^(l+t)*Rank.initialB n (d+1) order ≤
      (z^2*n)^order)
    (ok : (b-p^order)^order * p^((l+t)*order) ≤ 8^(l+t)*p^(l+t)*Rank.initialB n (d+1) order) :
    b ≤ z^832002 := by
  have hh := ok.trans cap
  rw [pow_mul p (l+t),← mul_pow] at hh
  have e := (Nat.pow_le_pow_iff_left (show order ≠ 0 by decide)).mp hh
  have nz := Nat.zero_lt_of_lt hs.positive
  have f := divide_cost nz hp e hs.enough (by decide : 2+reserve=832001+15168000)
  have g : z ≤ z^832001 := by
    simpa only [pow_one] using Nat.pow_le_pow_right nz (by decide : 1 ≤ 832001)
  have i := Nat.mul_le_mul_left (z^832001) (show 2 ≤ z from hs.positive)
  rw [show 832002=832001+1 by decide, pow_succ]
  omega

theorem buckets {w : ℕ} [Fact p.Prime]
    (cfg : Settings κ p m a) (hn : trigger κ p m a ≤ n)
    {x : Instance} (hx : Admissible x n κ w)
    (u : Carry.Pattern (internal κ n))
    (e : Rank.Dig p (high p m a (outer m a n)) × Rank.Dig p (band p m a (outer m a n))) :
    let r := outer m a n
    let B := root m a r ^ 832002
    let data := Rank.signedData p x (base κ) (n^κ) u
    let P := data.middle order (high p m a r) (band p m a r)
    (Rank.fiber data.left (P.full ∘ data.x) e).card ≤ B ∧
    (Rank.fiber data.right (P.full ∘ data.y) e).card ≤ B ∧
    (Rank.fiber data.target (P.full ∘ data.z) e).card ≤ B := by
  intro r B data P
  have hc := (max_le_iff.mp hn).1
  have hf := large_fit cfg hc
  have hok := size_ok cfg hc hx
  have hbase := base_ge κ
  have hb := cfg.big
  have hdim := hok.dims
  have hsmall : (internal κ n+1).choose order ≤ n :=
    (Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_right (by omega : 0 < internal κ n+1) (by decide : order ≤ 2*order)).trans
        (Rank.digit_power_le hbase cfg.κpos hok.small hok.large))
  have heig : 8^(high p m a r+band p m a r) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 8) (show high p m a r+band p m a r ≤
      high p m a r+(band p m a r+tail p m a r) by omega)).trans hdim.growth
  have price := sep_le hok.size hf hsmall hdim.prefixSize heig
  obtain ⟨b1,b2,b3⟩ := Rank.middle_buckets hx (by omega) (show base κ < p by omega)
    hok.big (by decide : 0 < order) _ _ u e
  have hi := big_enough cfg hn
  have hg := (joint_volume cfg r).1
  exact ⟨short_bucket hf hi hg price b1,short_bucket hf hi hg price b2,
    short_bucket hf hi hg price b3⟩

end Word3.Scale
