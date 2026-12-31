import DD.Early.Goods
import DD.Budget.PairCash
/-! Triple- and quadruple-mark excesses as operational credits.
Pairings refer to the same real mask in both time intervals. -/
namespace DD.Early
open Finset Clock Budget Price
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)
def extra4 (a b c d : V) (t : ℝ) := A.mean t (clear {a,b,c,d}) - q t^4
def fourCost (a b c d : V) (m : ℕ) :=
  premium A a b (clear {c,d}) + A.paidPair c d m

def cross (a b c d : V) :=
  A.hold a b + A.hold c d + A.hold a c + A.hold b d + A.hold a d + A.hold b c

@[fun_prop] theorem extra_cont (a b c d : V) : Continuous (extra4 A a b c d) :=
  by unfold extra4;fun_prop

variable {A} {a b c d : V} {X : Finset V}

theorem edge_four (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U)
    (hd : d ∈ A.U) {t : ℝ} (ht : 0 ≤ t) :
    q t^2*(A.co a b t + A.co c d t) ≤ extra4 A a b c d t := by
  have h := A.rates.toCover
  have r := Four.combine h ht {a,b} {c,d}
  rw [Four.pair_clear h ha hb,Four.pair_clear h hc hd,
    show ({a,b}∪{c,d}:Finset V) = {a,b,c,d} by ext;simp;tauto] at r
  have m := mul_nonneg (excess_nn h ht ha hb) (excess_nn h ht hc hd)
  rw [World.co_eq ha hb,World.co_eq hc hd,extra4]
  change _ ≤ avg A.J A.G A.x t A.U _ - _
  linarith only [r,m]

theorem split4 (hc : c ∈ A.U) (hd : d ∈ A.U) (t : ℝ) (a b : V) :
    gain A a b (clear {c,d}) t = extra4 A a b c d t - q t^2*A.co c d t := by
  rw [gain,pair_and,show ({a,b}∪{c,d}:Finset V) = {a,b,c,d} by ext;simp;tauto,
    extra4,World.co_eq hc hd]
  change avg A.J A.G A.x t A.U _ - q t^2 * avg A.J A.G A.x t A.U _ =
    avg A.J A.G A.x t A.U _ - _ - _
  rw [Four.pair_clear A.rates.toCover hc hd];ring

theorem fourLine (hc : c ∈ A.U) (hd : d ∈ A.U) (a b : V) (m : ℕ) :
    fourCost A a b c d m =
      Budget.early (fun t => Four.charge A.J A.G A.x A.U a b c d (fun t => p t^m) t) := by
  rw [fourCost,premium_eq,World.paidPair,bonus,←Lin.add]
  apply early_ext
  intro t _
  rw [gain,pair_and,show ({a,b}∪{c,d}:Finset V) = {a,b,c,d} by ext;simp;tauto,Four.charge]
  have e : avg A.J A.G A.x t A.U (clear {c,d}) - q t^2 = coin (A.σ {c,d}) t := by
    rw [Four.pair_clear A.rates.toCover hc hd,add_sub_cancel_left,←World.co_eq hc hd]
    rfl
  rw [e];rfl

theorem four_lower (sub : X ⊆ A.U) (lo : 69/50 ≤ A.μ X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) :
    4/3*Δ (A.μ X) + 1/10*θ (A.μ X) ≤ fourCost A a b c d 0 ∧
    4/3*Δ (A.μ X) + 36/1000*θ (A.μ X) ≤ fourCost A a b c d 1 := by
  obtain ⟨s,u⟩ := Four.four A.rates sub lo ha hb hc hd
  have upper (f : ℝ → ℝ) (h : ∀ t, dawn t → 0 ≤ f t ∧ f t ≤ 1)
      (t : ℝ) (ht : dawn t) :
      Four.charge A.J A.G A.x A.U a b c d f t ≤ 2 := by
    obtain ⟨v,w⟩ := h t ht
    have h1 := clear_unit (G:=A.G) A.rates.nonneg ht.1.le A.U {c,d}
    have h2 := clear_unit (G:=A.G) A.rates.nonneg ht.1.le A.U {a,b,c,d}
    have x := q_pos ht.1.le
    have y : q t ≤ 1 := sub_le_self _ (p_pos _).le
    have z : q t^2 ≤ 1 := pow_le_one₀ x y
    have u1 := mul_nonneg (sq_nonneg (q t)) h1.1
    have up := mul_le_mul_of_nonneg_left
      (show avg A.J A.G A.x t A.U (clear {c,d})-q t^2 ≤ 1 by linarith [sq_nonneg (q t)])
      (mul_nonneg v (sq_nonneg (q t)))
    have lowt := mul_le_of_le_one_right v z
    unfold Four.charge;linarith [h2.2]
  rw [fourLine (sub hc) (sub hd) _ _ 0,fourLine (sub hc) (sub hd) _ _ 1]
  simp only [pow_zero,pow_one]
  exact ⟨four_integrate s (upper _ fun _ _ => ⟨zero_le_one,le_rfl⟩),
    four_integrate u (upper _ fun _ t => ⟨(p_pos _).le,p_le t.1.le⟩)⟩

end
end DD.Early
