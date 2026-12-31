import DD.Late.Events
import DD.Late.Tangent
import DD.Late.Pairs
/-! Payments for the two simultaneous fixed-shape wet exchanges. -/
namespace DD.Clock
theorem Tail.sub {t : ℝ} {f g : ℝ → ℝ} {a b : ℝ} (u : Tail t f a) (v : Tail t g b) :
    Tail t (fun x => f x-g x) (a-b) := by
  simpa only [neg_one_mul,←sub_eq_add_neg] using u.add (v.scale (-1))
end DD.Clock

namespace DD.Late
open KSum Finset Clock Budget Price
noncomputable section

theorem pow_tail (n : ℕ) (z : 0 < n) :
    Tail Price.cut (fun t => p t^n) (s^n/n) := by
  have eq : (fun t => p t^n) = decay (n:ℝ) := funext (fun t => (decay_nat n t).symm)
  have a := I_formula (by exact_mod_cast z : 0 < (n:ℝ))
  rw [Price.I,decay_nat,p_cut] at a
  rwa [eq]

theorem cap22 : Tail Price.cut (fun t => reachCap 2 t * reachCap 2 t) full4 := by
  have e := (((pow_tail 2 (by decide)).scale 4).sub
    ((pow_tail 3 (by decide)).scale 4)).add (pow_tail 4 (by decide))
  convert e using 1
  · funext u;rw [reachCap,q];ring
  · unfold full4 δ δ₃;push_cast;ring

theorem cap21 : Tail Price.cut (fun t => reachCap 2 t*p t) (2*δ-δ₃) := by
  have e := ((pow_tail 2 (by decide)).scale 2).sub (pow_tail 3 (by decide))
  convert e using 1
  · funext u;rw [reachCap,q];ring
  · unfold δ δ₃;push_cast;ring

variable {V ι : Type} [DecidableEq V] {A : World V ι} {a b c d : V}

theorem tail_coin (x : a ∈ A.U) (y : b ∈ A.U) :
    Tail Price.cut (A.co a b) (Δ (A.μ {a,b})) := by
  have p := zero_lt_one.trans_le (pair_mu x y).1
  have h := (I_formula p).sub (pow_tail 2 (by decide))
  have eq : A.co a b = fun t => decay (A.μ {a,b}) t - Price.p t^2 :=
    funext fun t => by rw [World.co_eq x y,excess];rfl
  rw [eq,light_pair x y]
  simpa only [Nat.cast_ofNat,δ] using h

theorem cherries (x : a ∈ A.U) (y : b ∈ A.U) (z : c ∈ A.U) (w : d ∈ A.U) :
    full4 - 2*s*(Δ (A.μ {a,b})+Δ (A.μ {c,d})) ≤ A.last (together {a,b} {c,d}) := by
  apply independent_lower (cap22.sub (((tail_coin x y).add (tail_coin z w)).scale (2*s)))
  intro t ht
  rw [pair_visits x y,pair_visits z w]
  have n := cut_pos.le.trans ht
  have t1 : 0 ≤ A.co a b t := by rw [World.co_eq x y]; exact excess_nn A.rates.toCover n x y
  have t2 : 0 ≤ A.co c d t := by rw [World.co_eq z w]; exact excess_nn A.rates.toCover n z w
  have e : reachCap 2 t ≤ 2*s := by rw [reachCap,q];linarith [late_p ht,sq_nonneg (p t)]
  linarith only [mul_nonneg t1 t2,mul_le_mul_of_nonneg_right e (add_nonneg t1 t2)]

theorem mixed_cherry (x : a ∈ A.U) (y : b ∈ A.U) (z : c ∈ A.U) :
    2*δ-δ₃ - s*Δ (A.μ {a,b}) ≤ A.last (together {a,b} {c}) := by
  apply independent_lower (cap21.sub ((tail_coin x y).scale s))
  intro t ht
  rw [pair_visits x y,solo_visits z]
  have t1 : 0 ≤ A.co a b t := by rw [World.co_eq x y];exact excess_nn A.rates.toCover (cut_pos.le.trans ht) x y
  linarith only [mul_le_mul_of_nonneg_right (late_p ht) t1]

end
end DD.Late
