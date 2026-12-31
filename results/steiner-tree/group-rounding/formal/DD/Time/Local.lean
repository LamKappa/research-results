import DD.Time.Select
import DD.Time.Menu
import DD.Time.Rows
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
variable {cost : ∀ i, I i → Finset (V i) → ℚ} {j : ∀ i, I i} {k : ℕ}


/-- Price access for a specified group and mask. The entire function on
all masks of the graph is never materialized as a table. -/
def Local (Γ : Scope) {I V : Γ.I → Type} [∀ i, Enc (I i)] [∀ i, Enc (V i)]
    (cost : ∀ i, I i → Finset (V i) → ℚ) : Prop :=
  ∀ {Θ : Scope} (u : Sub Θ Γ) (j : ∀ i, I (u i)) (B : ∀ i, Finset (V (u i))),
    Fast Θ j → Fast Θ B → Fast Θ (fun i => cost (u i) (j i) (B i))

omit [∀ i, Fintype (V i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (V i)]
    [∀ i, DecidableEq (I i)] in
theorem Local.via (p : Local Γ cost) (u : Sub Δ Γ) :
    Local Δ (fun i => cost (u i)) :=
  fun q => p (u.comp q)

omit [∀ i, Fintype (V i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem coeff (p : Local Γ cost) (hj : Fast Γ j) (b : Fast Γ B)
    (s : ∀ i, (B i).card ≤ k) :
    Fast Γ (fun i => Clock.coeff (cost i (j i)) (B i)) := by
  apply (masks b k s).sum
  intro Δ u x t _
  have d := (b.via u).sdiff t
  exact (power d.card d.cardBound).qmul (p u _ _ (hj.via u) t)

structure Choice (Γ : Scope) {I V : Γ.I → Type} [∀ i, Enc (I i)]
    [∀ i, Enc (V i)] [∀ i, Fintype (I i)] (k : ℕ)
    (M : ∀ i, List (I i)) (F : ∀ i, I i → Finset (V i))
    (x : ∀ i, I i → ℚ) (cost : ∀ i, I i → Finset (V i) → ℚ) : Prop where
  ids : Fast Γ M
  body : Fast Γ F
  rates : Fast Γ x
  prices : Local Γ cost
  rank : ∀ i j, (F i j).card ≤ k

namespace Choice
variable (h : Choice Γ k M F x cost)
include h
omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (I i)] in
theorem via (u : Sub Δ Γ) :
    Choice Δ k (fun i => M (u i)) (fun i => F (u i)) (fun i => x (u i)) (fun i => cost (u i)) :=
  ⟨h.ids.via u,h.body.via u,h.rates.via u,Local.via (cost:=cost) h.prices u,fun _ _ => h.rank _ _⟩

omit [∀ i, Fintype (V i)] in
theorem value (v : Fast Γ j) (b : Fast Γ B) (s : ∀ i, (B i).card ≤ k) :
    Fast Γ (fun i => Clock.value (M i).toFinset (F i) (x i) (cost i (j i)) (B i)) := by
  apply (masks b k s).sum
  intro Δ u Y t q
  have z := coeff (cost:=fun i => cost (u i)) (Γ:=Δ)
    (fun s => h.prices (u.comp s)) (v.via u) t (fun i =>
    (Finset.card_le_card (Finset.mem_powerset.mp (q i))).trans (s (u i)))
  exact z.qdiv (mu (h.ids.toFinset.via u) (h.body.via u) (h.rates.via u) t)

omit [∀ i, Fintype (V i)] in
theorem potential (b : Fast Γ B) :
    Fast Γ (fun i => Clock.potential (M i).toFinset (F i) (x i) (cost i) (B i)) := by
  apply h.ids.toFinset.sum
  intro Δ u y v _
  have z := (h.via u).body.lookup v
  have f := (h.via u).value v ((b.via u).inter z)
    (fun i => (Finset.card_le_card Finset.inter_subset_right).trans (h.rank (u i) (y i)))
  exact ((h.rates.via u).lookup v).qmul f

omit [∀ i, Fintype (V i)] in
theorem find (b : Fast Γ B) :
    Fast Γ (fun i => best (M i) (F i) (x i) (cost i) (B i)) := by
  have c := h.potential b
  apply h.ids.find?
  intro Δ u y v _
  have h' := h.via u
  have body := h'.body.lookup v
  have live := (Fast.const (0:ℚ)).qlt (h'.rates.lookup v)
  have meets := ((b.via u).disjoint body).decideNot
  have pay := h.prices u _ _ v ((b.via u).inter body)
  have rest := h'.potential ((b.via u).sdiff body)
  exact live.decideAnd (meets.decideAnd ((pay.qadd rest).qle (c.via u)))

end Choice

end
end DD.Time
