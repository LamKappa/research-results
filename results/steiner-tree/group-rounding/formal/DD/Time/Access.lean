import Steiner.GraphTime
import Steiner.Sets
/-! Finite objects come with charged, uniform access, including in
every subcomputation. Here and below polynomial bounds use encoded bit
size, not costs treated as exact real arithmetic. -/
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

abbrev Universe (Γ : Scope) (X : Γ.I → Type) [∀ i, Enc (X i)] [∀ i, Fintype (X i)] :=
  Fast Γ (fun i => (Finset.univ : Finset (X i)))

structure Access (Γ : Scope) {V E : Γ.I → Type}
    [∀ i, Enc (V i)] [∀ i, Enc (E i)] [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
    (G : ∀ i, Network (V i) (E i)) (w : ∀ i, E i → ℚ)
    (vs : ∀ i, List (V i)) (es : ∀ i, List (E i)) : Prop where
  data : GraphData Γ G w
  names : Fast Γ vs
  ids : Fast Γ es
  vertex : Universe Γ V
  edge : Universe Γ E

namespace Access
omit [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] in
theorem via (h : Access Γ G w vs es) (u : Sub Δ Γ) :
    Access Δ (fun i => G (u i)) (fun i => w (u i)) (fun i => vs (u i))
      (fun i => es (u i)) :=
  ⟨h.data.via u,h.names.via u,h.ids.via u,h.vertex.via u,h.edge.via u⟩

theorem full (h : GraphData Γ G w) (v : Fast Γ vs) (e : Fast Γ es)
    (p : ∀ i x, x ∈ vs i) (s : ∀ i x, x ∈ es i) : Access Γ G w vs es :=
  ⟨h,v,e,v.domain p,e.domain s⟩

omit [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] in
theorem prices (h : Access Γ G w vs es) (p : Fast Γ P) :
    Fast Γ (fun i => ∑ e ∈ P i, w i e) :=
  p.sum w (fun u e he _ => h.data.price u e he)
end Access

omit [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (E i)] [∀ i, Fintype (V i)] in
theorem setFold (domain : Universe Γ E)
    {xs : ∀ i, List (V i)} (hl : Fast Γ xs) (start : Fast Γ P)
    (act : ∀ i, Finset (E i) → V i → Finset (E i))
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (s : ∀ i, Finset (E (u i))) (x : ∀ i, V (u i)),
      Fast Δ s → Fast Δ x → Fast Δ (fun i => act (u i) (s i) (x i))) :
    Fast Γ (fun i => (xs i).foldl (act i) (P i)) :=
  hl.foldl start act ⟨_,domain.space,fun _ _ _ => size_subset (Finset.subset_univ _)⟩
    (fun u s x p q _ _ => step u s x p q)

omit [∀ i, DecidableEq (E i)] in
theorem setIter (domain : Universe Γ E) (n : Fast Γ N) (p : Small Γ N)
    (q : ∀ i, ℕ → Finset (E i)) (base : Fast Γ (fun i => q i 0))
    (step : ∀ {Δ : Scope} (u : Sub Δ Γ) (j : Δ.I → ℕ),
      Fast Δ j → Small Δ j → Fast Δ (fun i => q (u i) (j i)) →
        Fast Δ (fun i => q (u i) (j i + 1))) : Fast Γ (fun i => q i (N i)) :=
  n.iter p q base ⟨_,domain.space,fun _ _ _ => size_subset (Finset.subset_univ _)⟩
    (fun u j h v f => step u j h ((p.down u).mono fun i => (v i).le) f)

end
end DD.Time
