import DD.Time.Stitch
import DD.Time.Prune
import DD.Scale.Algorithm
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
variable {buy : ∀ i, Scale.Engine (V i) (Scale.Edge (V i) (E i))}


/-- Implementable from its instance, after any polynomial substitution
of the ambient input. No outputs for a subproblem are supplied to it. -/
def Computable (Γ : Scope) {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    (B : ∀ i, Scale.Engine (V i) (E i)) : Prop :=
  ∀ {Θ : Scope} (u : Sub Θ Γ)
    (G : ∀ i, Network (V (u i)) (E (u i))) (w : ∀ i, E (u i) → ℚ)
    (vs : ∀ i, List (V (u i))) (es : ∀ i, List (E (u i)))
    (T : ∀ i, List (V (u i))) (r : ∀ i, V (u i)),
    Access Θ G w vs es → Fast Θ T → Fast Θ r →
      Fast Θ (fun i => B (u i) (G i) (w i) (vs i) (es i) (T i) (r i))

omit [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] in
theorem Computable.via {B : ∀ i, Scale.Engine (V i) (E i)} (h : Computable Γ B) (u : Sub Δ Γ) :
    Computable Δ (fun i => B (u i)) := fun s => h (u.comp s)

theorem subset_names (h : Fast Γ T) (a : Fast Γ g) (d : Fast Γ r) :
    Fast Γ (fun i => Scale.cell (T i) (g i) (r i)) :=
  h.filter _ (fun u _ x _ => ((a.via u).lookup x).eq (d.via u))

namespace Access
variable (h : Access Γ G w vs es) (m : Computable Γ buy)
include h m

theorem single (s : Fast Γ T) (a : Fast Γ f) (x : Fast Γ r) (q : Fast Γ b) :
    Fast Γ (fun i => Scale.box (buy i) (G i) (w i) (vs i) (es i) (f i)
      (r i) (T i) (b i)) := by
  have data := h.extend a x q
  have nodes := s.map f fun u _ v _ => (a.via u).lookup v
  have y := m (Sub.ident Γ) _ _ _ _ _ _ data nodes x
  exact h.repair a x s q y

theorem row (s : Fast Γ T) (a : Fast Γ f) (z : Fast Γ g) (q : Fast Γ b) :
    Fast Γ (fun i => Scale.row (buy i) (G i) (w i) (vs i) (es i) (T i)
      (f i) (g i) (b i)) := by
  have keys := s.toFinset.image g (fun u _ t _ => (z.via u).lookup t)
  apply keys.biUnion
  intro Θ u _ x _
  exact (h.via u).single (m.via u) (subset_names (s.via u) (z.via u) x)
    (a.via u) ((a.via u).lookup x) (q.via u)

theorem strip (s : Fast Γ T) (hn : Fast Γ N) (ns : Small Γ N)
    (W d : ℕ) {j : Γ.I → ℕ} (u : Fast Γ j) (t : Small Γ j) :
    Fast Γ (fun i => Scale.strip (buy i) (G i) (w i) (vs i) (es i) (T i)
      (N i) W d (j i)) := by
  have pos := (u.nmul (Fast.const W)).nadd (Fast.const d)
  have future := ((u.nadd (Fast.const 1)).nmul (Fast.const W)).nadd (Fast.const d)
  have sp := (t.mul (Poly.const W)).plus d
  have sf := ((t.plus 1).mul (Poly.const W)).plus d
  exact h.row m s (h.classes s hn ns pos sp W)
    (h.classes s hn ns future sf W) (Time.prices hn ns future sf W)

theorem variant (s : Fast Γ T) (hn : Fast Γ N) (ns : Small Γ N) (W d : ℕ) :
    Fast Γ (fun i => Scale.variant (buy i) (G i) (w i) (vs i) (es i) (T i) (N i) W d) := by
  have height := (((Fast.const 3).nmul hn).nadd (Fast.const W)).nadd (Fast.const 1)
  have sh := (((Poly.const 3).mul ns).plus W).plus 1
  refine setIter h.edge height sh
    (fun i => Scale.steps (buy i) (G i) (w i) (vs i) (es i) (T i) (N i) W d) h.floor ?_
  intro Θ u j z t p
  exact p.union ((h.via u).strip (m.via u) (s.via u) (hn.via u) (ns.down u) W d z t)

theorem solve (s : Fast Γ T) (hn : Fast Γ N) (ns : Small Γ N) (W : ℕ) :
    Fast Γ (fun i => Scale.solve (buy i) (G i) (w i) (vs i) (es i) (T i) (N i) W) := by
  let A := fun (i : Γ.I) => Scale.variant (buy i) (G i) (w i) (vs i) (es i) (T i) (N i) W
  have z := h.winner W (a:=A) (h.variant m s hn ns W)
  have cut := h.remove s z
  exact s.isEmpty.cond Fast.emptySet.some ((h.connect s h.ids.toFinset).cond cut.some Fast.none)

end Access
end
end DD.Time
