import DD.Time.Minimize
import DD.Time.Rows
import DD.LLP.Merge
namespace DD.Time
open KSum KSum.BT
noncomputable section
variable {Γ Δ : Scope} {I : Γ.I → Type}
    [∀ i, Enc (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (I i)]
    {J : ∀ i, Finset (I i)} {x a c : ∀ i, I i → ℚ}
    {r : ∀ i, (I i → ℚ) × ℚ}
    {R : ∀ i, List ((I i → ℚ) × ℚ)} {ε δ : Γ.I → ℚ} {N : Γ.I → ℕ}
variable {V : Γ.I → Type} [∀ i, Enc (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
  {F : ∀ i, I i → Finset (V i)} {U : ∀ i, List (V i)} {M : ∀ i, List (I i)}
  {B : ∀ i, Finset (V i)} {atom : ∀ i, V i → I i}


theorem normalized (dom : Universe Γ I) (h : Fast Γ J) (t : Fast Γ c) :
    Fast Γ (fun i => LLP.normalized (J i) (c i)) := by
  have total := h.sum c (fun u _ v _ => (t.via u).lookup v)
  exact dom.tabulate _ (fun u _ v => ((t.via u).lookup v).qdiv (total.via u))

theorem solver (dom : Universe Γ I) (f : Fast Γ F) (u : Fast Γ U)
    (l : Fast Γ M) (m : Fast Γ atom) (val : Fast Γ c)
    (n : Fast Γ N) (sn : Small Γ N) :
    Fast Γ (fun i => LLP.solver (F i) (U i) (M i) (atom i) (c i) (N i)) := by
  have cheap := normalized dom l.toFinset val
  have rows := table dom f u l
  have est := minimize dom l.toFinset rows cheap n sn
  exact repair dom l.toFinset f u.toFinset m est ((Fast.const (1:ℚ)).qdiv n.cast)

theorem rates (dom : Universe Γ I) (f : Fast Γ F) (u : Fast Γ U)
    (l : Fast Γ M) (m : Fast Γ atom) (val : Fast Γ c) :
    Fast Γ (fun i => LLP.solver (F i) (U i) (M i) (atom i) (c i)
      (LLP.precision (M i).toFinset.card (U i).toFinset.card)) := by
  have prec := (Fast.const 100000000000000).nmul
    ((l.toFinset.card.nadd ((Fast.const 6).nmul u.toFinset.card)).nadd (Fast.const 1))
  have len := (Poly.const 100000000000000).mul
    ((l.toFinset.cardBound.add ((Poly.const 6).mul u.toFinset.cardBound)).plus 1)
  exact solver dom f u l m val prec len

end
end DD.Time
