import DD.Scale.Passage
import DD.Scale.Quotient

namespace DD.Scale
open KSum Physical Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Network V E} {w : E → ℚ} {F H P D : Finset E} {T B : Finset V}
  {a b : ℝ} {r y : V} {f g j : V → V} {vs : List V} {es : List E}

def settled (G : Network V E) (c : E → ℝ) (F : Finset E)
    (B : Finset V) (b : ℝ) (h : V → V) :=
  ∀ x ∈ B, ∀ y ∈ B, Close G c F x y b → h x = h y

omit [DecidableEq E] in
theorem size_ge {U : Finset V} (ne : U.Nonempty) (f : V → V) :
    1 ≤ size U f := card_pos.mpr (ne.image f)

theorem old_union (c : E → ℝ) (p : ∀ i, 0 ≤ c i) (A B F : Finset E) :
    bill c ((A ∪ B) ∩ F) ≤ bill c (A ∩ F) + bill c (B ∩ F) := by
  have e : (A ∪ B) ∩ F = (A ∩ F) ∪ (B ∩ F) := by ext;simp;tauto
  rw [e];exact bill_union_le _ _ _ p

namespace Band
variable (s : Band G (fee w) H T f g a b) (k : F ⊆ H)
   (av : ∀ v, v ∈ vs) (ea : ∀ e, e ∈ es)
include s k av ea

theorem grows (nr : (bucket T g y).Nonempty) (r : V) (N : ℕ)
    (init : P ⊆ slice G (fee w) F b (bucket T g y))
    (cap : size (bucket T g y) (colors G f r vs es P) ≤ N) :
    ∃ Q, Q ⊆ slice G (fee w) F b (bucket T g y) ∧
      settled G (fee w) F (bucket T g y) b (colors G f r vs es Q) ∧
      bill (fee w) (Q ∩ pool G (fee w) F a T f) ≤
        bill (fee w) (P ∩ pool G (fee w) F a T f) + ((N:ℝ)-1)*a := by
  induction N using Nat.strong_induction_on generalizing P with
  | h N ih =>
    let B := bucket T g y
    let lab := colors G f r vs es
    let L := pool G (fee w) F a T f
    by_cases done : settled G (fee w) F B b (lab P)
    · have pos : 1 ≤ N := (size_ge nr _).trans cap
      have l : 1 ≤ (N:ℝ) := by exact_mod_cast pos
      exact ⟨P,init,done,le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr l) s.low)⟩
    have want : ∃ u ∈ B, ∃ v ∈ B, lab P u ≠ lab P v ∧ Close G (fee w) F u v b := by
      by_contra hh
      exact done (fun u mu v mv c => by
        by_contra ne;exact hh ⟨u,mu,v,mv,ne,c⟩)
    obtain ⟨u,mu,v,mv,d,R,hR,link,cheap⟩ := passage s k (protect G f r av ea P B) want
    let W := P ∪ R
    have merge : lab W u = lab W v :=
      embedded_eq _ _ _ ea (reach_mono _ subset_union_right link)
    have decrease : size B (lab W) < size B (lab P) :=
      shrinks (no_increase G f r vs ea subset_union_left B) mu mv d merge
    have lt := decrease.trans_le cap
    obtain ⟨Q,sub,q,e⟩ := ih _ lt (P:=W) (union_subset init hR) le_rfl
    refine ⟨Q,sub,q,e.trans ?_⟩
    have le : (size B (lab W):ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt lt
    have z := mul_le_mul_of_nonneg_right le s.low
    change bill (fee w) ((P ∪ R) ∩ L) + ((size B (lab W):ℝ)-1)*a ≤
      bill (fee w) (P ∩ L) + ((N:ℝ)-1)*a
    change bill (fee w) (R ∩ L) ≤ a at cheap
    linarith only [cheap,z,old_union (fee w) s.nn P R L]

theorem purchase (nr : (bucket T g y).Nonempty) (r : V) :
    ∃ Q, Q ⊆ slice G (fee w) F b (bucket T g y) ∧
      settled G (fee w) F (bucket T g y) b (colors G f r vs es Q) ∧
      bill (fee w) Q ≤
      bill (fee w) (slice G (fee w) F b (bucket T g y) \ pool G (fee w) F a T f) +
        ((size (bucket T g y) f:ℝ)-1)*a := by
  have base := coarser (protect G f r av ea ∅ (bucket T g y))
  obtain ⟨Q,u,m,h⟩ := s.grows k av ea nr r _ (empty_subset _) base
  rw [empty_inter,show bill (fee w) ∅ = 0 by simp [bill],zero_add] at h
  refine ⟨Q,u,m,?_⟩
  let B := pool G (fee w) F a T f
  have eq : bill (fee w) (Q \ B) + bill (fee w) (Q ∩ B) = bill (fee w) Q := by
    have s := sum_sdiff (f:=fee w) (show Q ∩ B ⊆ Q from inter_subset_left)
    simpa [bill] using s
  rw [←eq]
  exact add_le_add (price_mono s.nn (sdiff_subset_sdiff u (Subset.refl _))) h
end Band
end
end DD.Scale
