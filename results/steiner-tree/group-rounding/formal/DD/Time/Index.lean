import DD.Time.Access
import DD.Scale.Pairs
import DD.Scale.Offsets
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


open Scale

theorem prices {k : Γ.I → ℕ} (hn : Fast Γ N) (ns : Small Γ N)
    (hk : Fast Γ k) (ks : Small Γ k) (W : ℕ) :
    Fast Γ (fun i => Scale.price (N i) W (k i)) := by
  have num := (hk.pow2 ks).cast
  have den := ((hn.nadd (Fast.const W)).pow2 (ns.plus W)).cast
  exact (num.qdiv den).congr fun i => by simp [Scale.price]

namespace Access
variable (h : Access Γ G w vs es)
include h

omit [∀ i, DecidableEq (E i)] in
theorem affordable {y : ∀ i, V i}
    (x : Fast Γ r) (z : Fast Γ y) (s : Fast Γ b) :
    Fast Γ (fun i => Scale.check (G i) (w i) (es i) (b i) (r i) (y i)) := by
  have p := h.data.shortest h.ids x z
  apply p.optionCases
  · intro Θ u no
    exact (Fast.const false).congr fun i => by simp [Scale.check,no i]
  · intro Θ u q hq yes
    exact (hq.fst.qle (s.via u)).congr fun i => by simp [Scale.check,yes i]

omit [∀ i, DecidableEq (E i)] in
theorem arcs (ht : Fast Γ T) (s : Fast Γ b) :
    Fast Γ (fun i => Scale.pairs (G i) (w i) (es i) (T i) (b i)) :=
  (ht.product ht).filter _ (fun u _ v _ =>
    (h.via u).affordable v.fst v.snd (s.via u))

omit [∀ i, DecidableEq (E i)] in
theorem index (ht : Fast Γ T) (s : Fast Γ b) :
    Fast Γ (fun i => Scale.index (G i) (w i) (es i) (T i) (b i)) := by
  have p := (GraphData.pairsZero Γ V).mergers (h.arcs ht s)
  refine h.vertex.tabulate _ ?_
  intro Θ u _ x
  exact (p.via u).label x

omit [∀ i, DecidableEq (E i)] in
theorem classes (ht : Fast Γ T) (hn : Fast Γ N) (ns : Small Γ N)
    {k : Γ.I → ℕ} (hk : Fast Γ k) (ks : Small Γ k) (W : ℕ) :
    Fast Γ (fun i => Scale.classes (G i) (w i) (es i) (T i) (N i) W (k i)) :=
  h.index ht (Time.prices hn ns hk ks W)
end Access
end
end DD.Time
