import DD.Time.Lift
import DD.Time.Index
import DD.Scale.Restore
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
open DD.Scale
variable (h : Access Γ G w vs es)
include h

theorem path {x : ∀ i, V i × V i} (z : Fast Γ x) :
    Fast Γ (fun i => Scale.path (G i) (w i) (es i) (x i)) := by
  apply (h.data.shortest h.ids z.fst z.snd).optionCases
  · intro Θ u n
    exact Fast.emptySet.congr fun i => by rw [Scale.path,n i]
  · intro Θ u y v m
    exact v.snd.toFinset.congr fun i => by rw [Scale.path,m i]

theorem join (a : Fast Γ f) (x : Fast Γ r) (p : Fast Γ P)
    {y : ∀ i, V i × V i} (z : Fast Γ y) :
    Fast Γ (fun i => addLink (G i) (w i) (vs i) (es i) (f i) (r i) (P i) (y i)) :=
  Fast.ite ((h.color a x p z.fst).eq (h.color a x p z.snd)) p (p.union (h.path z))

theorem repair (a : Fast Γ f) (x : Fast Γ r) (ht : Fast Γ T) (q : Fast Γ b)
    {Y : ∀ i, Finset (Edge (V i) (E i))} (z : Fast Γ Y) :
    Fast Γ (fun i => Scale.repair (G i) (w i) (vs i) (es i) (f i) (r i) (T i) (b i) (Y i)) :=
  setFold h.edge (h.arcs ht q) (Time.projection z)
    (fun i => addLink (G i) (w i) (vs i) (es i) (f i) (r i))
    (fun u _ _ p s => (h.via u).join (a.via u) (x.via u) p s)
end Access
end
end DD.Time
