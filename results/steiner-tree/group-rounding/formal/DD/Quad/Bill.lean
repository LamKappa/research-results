import DD.Quad.Price
namespace DD.Four
open DD.Clock DD.Price Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V} {x : ι → ℝ}
    {A : Finset V} {a b c d : V}

set_option maxHeartbeats 1000000 in
theorem expand (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (t : ℝ) :
    avg J G x t A (clear {a,b,c,d}) - q t^4 =
      (decay (mu J G x {a,b}) t + decay (mu J G x {a,c}) t + decay (mu J G x {a,d}) t +
       decay (mu J G x {b,c}) t + decay (mu J G x {b,d}) t + decay (mu J G x {c,d}) t -
       6 * decay 2 t) -
      (decay (mu J G x {b,c,d}) t + decay (mu J G x {a,c,d}) t +
       decay (mu J G x {a,b,d}) t + decay (mu J G x {a,b,c}) t - 4 * decay 3 t)
      + decay (mu J G x {a,b,c,d}) t - decay 4 t := by
  have e : clear {a,b,c,d} = fun U =>
      (1:ℝ) - unmarked {a} U - unmarked {b} U - unmarked {c} U - unmarked {d} U +
      (unmarked {a,b} U + unmarked {a,c} U + unmarked {a,d} U +
       unmarked {b,c} U + unmarked {b,d} U + unmarked {c,d} U) -
      (unmarked {b,c,d} U + unmarked {a,c,d} U + unmarked {a,b,d} U +
       unmarked {a,b,c} U) + unmarked {a,b,c,d} U := by
    funext S
    by_cases u : a ∈ S <;> by_cases v : b ∈ S <;> by_cases w : c ∈ S <;>
      by_cases z : d ∈ S <;>
      norm_num [clear,unmarked,disjoint_insert_left,insert_subset_iff,u,v,w,z]
  rw [e]
  simp only [avg_sub,avg_add,avg_const,survival,insert_subset_iff,singleton_subset_iff,
    ha,hb,hc,hd,true_and,ite_true,h.full _ ha,h.full _ hb,h.full _ hc,h.full _ hd]
  have e2 : decay 2 t = p t ^ 2 := by simpa using decay_nat 2 t
  have e3 : decay 3 t = p t ^ 3 := by simpa using decay_nat 3 t
  have e4 : decay 4 t = p t ^ 4 := by simpa using decay_nat 4 t
  rw [e2,e3,e4,q]
  unfold p
  ring

def pairPart (r : Row) (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (a b c d : V) :=
  r.F' (mu J G x {a,b}) + r.F' (mu J G x {a,c}) + r.F' (mu J G x {a,d}) +
  r.F' (mu J G x {b,c}) + r.F' (mu J G x {b,d}) + r.F' (mu J G x {c,d}) - 6*r.F' 2

def full (r : Row) (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (a b c d : V) :=
  pairPart r J G x a b c d -
    r.loss (mu J G x {b,c,d}) (mu J G x {a,c,d}) (mu J G x {a,b,d}) (mu J G x {a,b,c}) +
    r.F' (mu J G x {a,b,c,d}) - r.F' 4

def net (r : Row) (J : Finset ι) (G : ι → Finset V) (x : ι → ℝ) (A B : Finset V) (t : ℝ) :=
  decay r.j t * (avg J G x t A (clear B) - q t^4)

theorem shifted (r : Row) (g : r.Good) {b : ℝ} (hb : 0 < b) :
    Area 0 cut (fun t => decay r.j t * decay b t) (r.F' b) := by
  have eq : (fun t => decay r.j t * decay b t) = decay (b+r.j) := by
    funext t; rw [decay_add,mul_comm]
  rw [eq]
  exact F_formula (by linarith [g.j0])

set_option maxHeartbeats 800000 in
theorem integral (r : Row) (g : r.Good) (h : Cover J G x A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    Area 0 cut (net r J G x A {a,b,c,d}) (full r J G x a b c d) := by
  have s {B : Finset V} (m : B ⊆ A) (n : B.Nonempty) :=
    shifted r g (zero_lt_one.trans_le (h.lower m n))
  have p (i j) (a : i ∈ A) (b : j ∈ A) := s (B:={i,j}) (by simp [insert_subset_iff,a,b])
    (insert_nonempty ..)
  have t (i j k) (a : i ∈ A) (b : j ∈ A) (c : k ∈ A) :=
    s (B:={i,j,k}) (by simp [insert_subset_iff,a,b,c]) (insert_nonempty ..)
  have y := s (B:={a,b,c,d}) (by simp [insert_subset_iff,ha,hb,hc,hd]) (insert_nonempty ..)
  have pair := (((((p a b ha hb).add (p a c ha hc)).add (p a d ha hd)).add
    (p b c hb hc)).add (p b d hb hd)).add (p c d hc hd)
  have three := (((t b c d hb hc hd).add (t a c d ha hc hd)).add (t a b d ha hb hd)).add
    (t a b c ha hb hc)
  have aa := pair.sub ((shifted r g (by norm_num : (0:ℝ) < 2)).scale 6)
  have bb := three.sub ((shifted r g (by norm_num : (0:ℝ) < 3)).scale 4)
  have z := ((aa.sub bb).add y).sub (shifted r g (by norm_num : (0:ℝ) < 4))
  unfold full pairPart Row.loss
  convert z using 1
  funext u
  rw [net,expand h ha hb hc hd]
  ring

theorem six_squares (a b c d e f : ℝ) :
    (a+b+c+d+e+f)^2 ≤ 6*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (a-f),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (b-f),
    sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (c-f),sq_nonneg (d-e),sq_nonneg (d-f),
    sq_nonneg (e-f)]

theorem pair_price (r : Row) (g : r.Good) (h : Cover J G x A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) :
    r.kernel (pairs J G x a b c d) ≤ pairPart r J G x a b c d := by
  have e (i j) (hi : i ∈ A) (hj : j ∈ A) :
      r.c * sigma J G x {i,j} + 6*r.b*(sigma J G x {i,j})^2 ≤
      r.F' (mu J G x {i,j}) - r.F' 2 := by
    rw [mu_pair h hi hj]
    exact r.pair_pay g (pair_bounds h hi hj).1 (pair_bounds h hi hj).2
  have w := mul_le_mul_of_nonneg_left (six_squares (sigma J G x {a,b}) (sigma J G x {a,c})
    (sigma J G x {a,d}) (sigma J G x {b,c}) (sigma J G x {b,d}) (sigma J G x {c,d})) g.b0
  unfold Row.kernel pairs pairPart
  linarith only [w,e a b ha hb,e a c ha hc,e a d ha hd,e b c hb hc,e b d hb hd,e c d hc hd]
end
end DD.Four
