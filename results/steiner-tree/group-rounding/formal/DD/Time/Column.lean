import DD.Time.Profile
import DD.Time.Order
import DD.Scale.Column
import DD.Time.Engine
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


theorem subroutine (h : Access Γ G w vs es) (root : Fast Γ r) (s : Fast Γ T) (k : ℕ) :
    Fast Γ (fun i => Column.run k (G i) (w i) (vs i) (es i) (T i) (r i)) := by
  obtain ⟨b,t⟩ := column_data k h.vertex
  exact h.execute (column_domain k h.vertex) b root s (column_ids k s) t k (fun _ j => j.property)

theorem implement (ρ : ℕ) :
    Computable Γ (fun i => Column.request (V:=V i) (E:=E i) ρ) := by
  intro Θ u G w vs es T r data ht hr
  have k : Fast Θ (fun i => Scale.filtered (T i) (r i)) :=
    ht.filter _ (fun b _ x _ => (x.eq (hr.via b)).decideNot)
  exact k.isEmpty.cond Fast.emptySet (subroutine data hr k _)

end
end DD.Time
