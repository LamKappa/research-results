import DD.Time.Policy
import DD.Time.Solver
namespace DD.Time
open KSum KSum.BT
noncomputable section
variable {Γ Δ : Scope} {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    {G : ∀ i, Network (V i) (E i)} {w : ∀ i, E i → ℚ}
    {vs T : ∀ i, List (V i)} {es : ∀ i, List (E i)}
    {P : ∀ i, Finset (E i)} {r : ∀ i, V i}
    {f g : ∀ i, V i → V i} {b : Γ.I → ℚ} {N : Γ.I → ℕ}


namespace Access
variable {I : Γ.I → Type} [∀ i, Enc (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
   {M : ∀ i, List (I i)} {F : ∀ i, I i → Finset (V i)}
   {atom : ∀ i, V i → I i}
variable (h : Access Γ G w vs es)
include h

theorem priceTable (dom : Universe Γ I) (bf : Fast Γ F) (root : Fast Γ r) (k : ℕ) :
    Fast Γ (fun i j =>
      gross (w i) (offers (G i) (w i) (vs i) (es i) (r i) k (F i)) j (F i j)) := by
  exact dom.tabulate _ (fun u j hj => h.cash bf root k u j _ hj ((bf.via u).lookup hj))

theorem execute (dom : Universe Γ I) (bf : Fast Γ F) (root : Fast Γ r) (s : Fast Γ T)
    (ids : Fast Γ M) (m : Fast Γ atom) (k : ℕ) (b : ∀ i j, (F i j).card ≤ k) :
    Fast Γ (fun i => LLP.entry (F i) (T i) (M i) (atom i) (w i)
      (offers (G i) (w i) (vs i) (es i) (r i) k (F i))) := by
  let cost := fun i => gross (w i) (offers (G i) (w i) (vs i) (es i) (r i) k (F i))
  let x := fun i => LLP.solver (F i) (T i) (M i) (atom i) (fun j => cost i j (F i j))
    (LLP.precision (M i).toFinset.card (T i).toFinset.card)
  have xp : Fast Γ x := rates dom bf s ids m (h.priceTable dom bf root k)
  have v : Choice Γ k M F x cost := ⟨ids,bf,xp,h.cash bf root k,b⟩
  exact h.purchase bf root k (v.select h.vertex s.toFinset s.toFinset.card s.toFinset.cardBound)
end Access

end
end DD.Time
