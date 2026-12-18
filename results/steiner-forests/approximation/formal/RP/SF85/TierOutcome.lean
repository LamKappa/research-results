import RP.SF85.Wage
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] 
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Sweep
open Tickets (Page)
variable [Nonempty V] [QCode D] {j₀ : ℕ}

omit [DecidableEq D] [Fintype E] [Nonempty V] [QCode D] in
theorem toll_value (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) :
    (g.labels P h).card*(g.counter P h hp).tol = ε*g.volume h P := by
  let b := g.counter P h hp
  change (b.size:ℚ)*(Rates.ε*b.Y/b.size)=_
  rw [mul_div_cancel₀ _ b.size_pos.ne', show b.Y=g.volume h P from Net.labels_sum hh]
  rfl

def contribution (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (p : E → Mask D) (s : Prices D) (b : ListOf D) :=
  g.Account P h (g.travel P F h periods p (finalMask g P F T)) s (Parcel.rate g P h s b)

def startPrice (g : Net V E D) (P F : Finset E) (h : History E) (Y : ℚ) :=
  2*R85.u*(g.bill F-g.volume h P)+5005*ε*g.bill F-k*Y


omit [Nonempty V] [QCode D] in
theorem horizon_money (K : ℕ) :
    (1000000:ℚ)*(K:ℚ)*periods^3 ≤ ((10^6*K*visits^3:ℕ):ℚ) := by
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,visits]
  rw [show (10:ℚ)^6=1000000 by norm_num]

omit [Nonempty V] [QCode D] in
theorem horizon_size (K : ℕ) : K ≤ 10^6*K*visits^3 :=
  (Nat.le_mul_of_pos_left K (by decide : 0<10^6)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos Sweep.positive _))

omit [Nonempty V] [QCode D] in
theorem prepare_tier [tune : Precision] (hj : j₀ < visits)
    (hbase : baseRank=horizonAt (indexAt j₀)) :
    let n := indexAt j₀
    let K := arity n
    1≤K ∧ K ≤ baseRank ∧
    (1000000:ℚ)*(K:ℚ)*periods^3 ≤ baseRank ∧
    baseRank ≤ maximum horizonAt ∧ threshold rounds ≤ seatsAt n := by
  intro n K
  have he : threshold rounds ≤ seatsAt n := by
    unfold threshold rounds
    rw [hbase]
    exact le_rfl
  exact ⟨arity_pos n,(horizon_size K).trans hbase.ge,
    (horizon_money K).trans (Nat.cast_le.mpr hbase.ge),
    hbase.trans_le (maximum_bound horizonAt hj),he⟩
end Scene
end Season
end Era
end
end R85
