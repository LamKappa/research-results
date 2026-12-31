import DD.Time.Access
import DD.Scale.Prune
import DD.Scale.Pick
import DD.Scale.Powers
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
variable (h : Access Γ G w vs es)
include h

theorem connect (ht : Fast Γ T) (p : Fast Γ P) :
    Fast Γ (fun i => Scale.spansTest (G i) (es i) (T i) (P i)) := by
  have ids := h.ids.filter (fun i x => decide (x ∈ P i))
    (fun u _ v _ => (p.via u).setMem v)
  have keys := h.data.mergers ids
  apply ht.all
  intro Θ u x hx _
  apply (ht.via u).all
  intro Ω t y hy _
  have tab := keys.via (u.comp t)
  exact (tab.label (hx.via t)).eq (tab.label hy)

theorem remove (ht : Fast Γ T) (p : Fast Γ P) :
    Fast Γ (fun i => Scale.polish (G i) (es i) (T i) (P i)) := by
  refine setFold h.edge h.ids p (fun i => Scale.improve (G i) (es i) (T i)) ?_
  intro Θ u s x hs hx
  have erase := hs.erase hx
  exact ((h.via u).connect (ht.via u) erase).cond erase hs

omit [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] in
theorem winner (W : ℕ) {a : ∀ i, ℕ → Finset (E i)} (p : ∀ n, Fast Γ (fun i => a i n)) :
    Fast Γ (fun i => Scale.winner (w i) (a i) W) := by
  induction W with
  | zero => exact p 0
  | succ n ih =>
    have b := (h.prices (p n)).qle (h.prices ih)
    exact Fast.ite b (p n) ih

omit [∀ i, DecidableEq (V i)] in
theorem floor : Fast Γ (fun i => Scale.floorSet (w i) (es i)) :=
  (h.ids.filter (fun i e => decide (w i e = 0))
    (fun u x hx _ => (h.data.price u x hx).eq (Fast.const 0))).toFinset

end Access
end
end DD.Time
