import DD.Quad.Match
import DD.Quad.Bill
namespace DD.Four
open DD.Clock DD.Price Finset
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V} {x : ι → ℝ}
    {A X : Finset V} {a b c d : V}

theorem paired_pointwise (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    pairs J G x a b c d * (q t^2 * (t*decay 2 t)) ≤
      3*(avg J G x t A (clear {a,b,c,d}) - q t^4) := by
  have u := pair_event h ha hb hc hd ht
  have v := pair_event h ha hc hb hd ht
  have w := pair_event h ha hd hb hc ht
  have e : ({a,b} ∪ {c,d} : Finset V) = {a,b,c,d} := by ext;simp;tauto
  have g : ({a,c} ∪ {b,d} : Finset V) = {a,b,c,d} := by ext;simp;tauto
  have f : ({a,d} ∪ {b,c} : Finset V) = {a,b,c,d} := by ext;simp;tauto
  rw [e] at u;rw [g] at v;rw [f] at w
  unfold pairs
  linarith only [u,v,w]

theorem paired (r : Row) (g : r.Good) (h : Twig.Rates J G x A)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    {M : ℝ} (sub : mu J G x {a,b,c,d} ≤ M) (big : 5/2 ≤ mu J G x {a,b,c,d}) :
    r.need M ≤ full r J G x a b c d := by
  have cov := h.toCover
  have lo := (count h ha hb hc hd).sum
  have nn : 0 ≤ pairs J G x a b c d := by
    unfold pairs
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (pair_bounds cov ha hb).1 (pair_bounds cov ha hc).1) (pair_bounds cov ha hd).1)
      (pair_bounds cov hb hc).1) (pair_bounds cov hb hd).1) (pair_bounds cov hc hd).1
  have p := r.far g big sub lo nn
  apply p.trans
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<3),mul_comm _ (pairs ..),mul_comm _ (3:ℝ)]
  refine ((pair_moment r g).scale _).le ((integral r g cov ha hb hc hd).scale _)
    cut_pos.le ?_
  intro t ht _
  unfold net
  have y := paired_pointwise cov ha hb hc hd ht
  linarith only [mul_le_mul_of_nonneg_left y (decay_pos r.j t).le]

theorem regular (r : Row) (g : r.Good) (h : Twig.Rates J G x A)
    (xa : X ⊆ A) (lo : 69/50 ≤ mu J G x X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (u : 8/5 ≤ mu J G x {b,c,d}) (v : 8/5 ≤ mu J G x {a,c,d})
    (w : 8/5 ≤ mu J G x {a,b,d}) (z : 8/5 ≤ mu J G x {a,b,c}) :
    r.need (mu J G x X) ≤ full r J G x a b c d := by
  have aa := xa ha
  have ab := xa hb
  have ac := xa hc
  have ad := xa hd
  have cov := h.toCover
  have sub := cov.mono (B:=X) (A:={a,b,c,d}) (by simp [insert_subset_iff,ha,hb,hc,hd])
  rcases le_total (5/2) (mu J G x {a,b,c,d}) with large|small
  · exact paired r g h aa ab ac ad sub large
  have st := count h aa ab ac ad
  have paid := r.typical g st u v w z
    (triple_mu_le cov ab ac ad) (triple_mu_le cov aa ac ad)
    (triple_mu_le cov aa ab ad) (triple_mu_le cov aa ab ac) sub lo small
  unfold full
  exact paid.trans (sub_le_sub_right (add_le_add
    (sub_le_sub_right (pair_price r g cov aa ab ac ad) _) le_rfl) _)
end DD.Four
