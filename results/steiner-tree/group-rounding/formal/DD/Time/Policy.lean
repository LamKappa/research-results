import DD.Time.Local
import DD.Round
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


namespace Choice
variable (h : Choice Γ k M F x cost)
include h

omit [∀ i, Fintype (V i)] in
theorem contract (b : Fast Γ B) :
    Fast Γ (fun i => Time.contract (M i) (F i) (x i) (cost i) (B i)) :=
  ((h.find b).optionMap (fun i j => (B i) \ F i j)
    (fun u _ v _ => (b.via u).sdiff ((h.body.via u).lookup v))).getD b

omit [∀ i, Fintype (V i)] in
theorem emit (b : Fast Γ B) :
    Fast Γ (fun i => Time.emit (M i) (F i) (x i) (cost i) (B i)) :=
  (h.find b).optionMap (fun i j => (j,B i ∩ F i j))
    (fun u _ v _ => v.pair ((b.via u).inter ((h.body.via u).lookup v)))

theorem select (dom : Universe Γ V) (b : Fast Γ B) (n : Fast Γ N) (p : Small Γ N) :
    Fast Γ (fun i => Clock.run (M i) (F i) (x i) (cost i) (N i) (B i)) := by
  let f := fun i => Time.contract (M i) (F i) (x i) (cost i)
  let g := fun i => Time.emit (M i) (F i) (x i) (cost i)
  refine (efficient (step:=f) (emit:=g) n p b
    ⟨_,dom.space,fun _ _ _ => size_subset (Finset.subset_univ _)⟩ ?_ ?_).congr
      (fun i => (same_order ..).symm)
  · exact fun u _ h1 => (h.via u).contract h1
  · exact fun u _ h1 => (h.via u).emit h1
end Choice

variable {E : Γ.I → Type} [∀ i, Enc (E i)] [∀ i, DecidableEq (E i)] [∀ i, Fintype (E i)]
  {G : ∀ i, Network (V i) (E i)} {w : ∀ i, E i → ℚ}
  {vs : ∀ i, List (V i)} {es : ∀ i, List (E i)}
  {r : ∀ i, V i}

def offers {A D J : Type} (G : Network A D) [DecidableEq A] [DecidableEq D] (w : D → ℚ) (vs : List A)
    (es : List D) (r : A) (k : ℕ) (F : J → Finset A) :=
  fun j => Menu.offer G w vs es r k (F j)

namespace Access
variable (h : Access Γ G w vs es)
include h

theorem cash (f : Fast Γ F) (v : Fast Γ r) (k : ℕ) :
    Local Γ (fun i => gross (w i) (offers (G i) (w i) (vs i) (es i) (r i) k (F i))) := by
  intro Δ u j B y b
  have z := (h.via u).offer (v.via u) b ((f.via u).lookup y) k
  exact (h.via u).prices z

theorem purchase (f : Fast Γ F) (v : Fast Γ r) (k : ℕ)
    {L : ∀ i, List (I i × Finset (V i))} (t : Fast Γ L) :
    Fast Γ (fun i => bought (offers (G i) (w i) (vs i) (es i) (r i) k (F i)) (L i)) := by
  let path := fun i => offers (G i) (w i) (vs i) (es i) (r i) k (F i)
  refine (t.toFinset.biUnion (fun i e => path i e.1 e.2) ?_).congr
    (fun i => (purchase_eq (path i) (L i)).symm)
  exact fun u _ z _ => (h.via u).offer (v.via u) z.snd ((f.via u).lookup z.fst) k

end Access

end
end DD.Time
