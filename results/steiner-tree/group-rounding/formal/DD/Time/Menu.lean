import DD.Time.Access
import DD.Menu.Best
import DD.Menu.Bodies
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


section
variable {B : ∀ i, Finset (V i)} {L : ∀ i, List (Finset (E i))}

omit [∀ i, Fintype (V i)] in
theorem words (t : Fast Γ T) (k : ℕ) : Fast Γ (fun i => Menu.words (T i) k) := by
  induction k with
  | zero => exact Fast.emptySet.singleton
  | succ k ih =>
    exact ih.append (t.flatMap (fun i x => (Menu.words (T i) k).map (insert x))
      fun u x hx _ => (ih.via u).map (fun i => insert (x i))
        (fun v _ h _ => h.insert (hx.via v)))

omit [∀ i, Fintype (V i)] in
theorem groups (t : Fast Γ T) (k : ℕ) : Fast Γ (fun i => Menu.groups (T i) k) :=
  (words t k).filter _ (fun _ _ w _ => (w.eq Fast.emptySet).decideNot)

omit [∀ i, Fintype (V i)] in
theorem masks (s : Fast Γ B) (k : ℕ) (v : ∀ i, (B i).card ≤ k) :
    Fast Γ (fun i => (B i).powerset) := by
  apply (words s.setList k).toFinset.congr
  intro i
  rw [Menu.word_power (by rw [canonical_toFinset];exact v i),canonical_toFinset]

omit [∀ i, Fintype (E i)] in
theorem choices (s : Fast Γ L) (k : ℕ) : Fast Γ (fun i => Menu.choices (L i) k) := by
  induction k with
  | zero => exact Fast.emptySet.singleton
  | succ k ih =>
    exact ih.append (s.flatMap (fun i x => (Menu.choices (L i) k).map (fun H => x ∪ H))
      fun u x hx _ => (ih.via u).map (fun i h => x i ∪ h)
        (fun v _ h _ => (hx.via v).union h))

namespace Access
variable (h : Access Γ G w vs es)
include h
theorem menu : Fast Γ (fun i => Menu.menu (G i) (w i) (vs i) (es i)) := by
  apply (h.names.product h.names).filterMap
  intro Θ u t ht _
  have q := (h.data.via u).shortest (h.ids.via u) ht.fst ht.snd
  exact q.optionMap _ (fun _ _ row _ => row.snd.toFinset)

theorem accepts {A : ∀ i, Finset (V i)} (s : Fast Γ r) (a : Fast Γ A)
    (b : Fast Γ B) (p : Fast Γ P) :
    Fast Γ (fun i => Menu.accepts (G i) (vs i) (es i) (r i) (B i) (A i) (P i)) := by
  have tab := h.data.mergers (h.ids.filter (fun i e => decide (e ∈ P i))
    (fun u _ v _ => (p.via u).setMem v))
  have hits := (b.sdiff a).insert s
  apply h.names.all
  intro Δ u x t _
  refine ((a.via u).setMem t).bnot.bor ?_
  apply (h.names.via u).any
  intro Θ v y i _
  let z := u.comp v
  exact ((hits.via z).setMem i).band
    (((tab.via z).label (t.via v)).eq ((tab.via z).label i))

theorem offer {A : ∀ i, Finset (V i)} (s : Fast Γ r) (a : Fast Γ A)
    (b : Fast Γ B) (k : ℕ) :
    Fast Γ (fun i => Menu.offer (G i) (w i) (vs i) (es i) (r i) k (B i) (A i)) := by
  have offers := (choices h.menu (2*k)).filter
    (fun i => Menu.accepts (G i) (vs i) (es i) (r i) (B i) (A i))
    (fun u _ p _ => (h.via u).accepts (s.via u) (a.via u) (b.via u) p)
  exact (offers.argmin (fun i => Menu.tally (w i))
    (fun u _ p _ => (h.via u).prices p)).getD Fast.emptySet
end Access
end

end
end DD.Time
