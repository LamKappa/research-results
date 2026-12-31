import BOne.AccumulateRun

/-! Absorb polylogarithmic factors into the instruction clock.
This lemma preserves the executed code and its output relation. -/
set_option autoImplicit false
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {P : Goal X} {M N S T B L : X → ℕ}
    {f : (x : X) → Fin (M x) → ℤ}

theorem rescale (h : Does C T P) (v : ∃ k, ∀ x, T x+1 ≤ charge (C.n x) (L x) k) :
    Does C L P := by
  obtain ⟨k,hk⟩ := v
  obtain ⟨c,a,b,l,g⟩ := h
  refine ⟨c,a,b,k+l,fun {x _ _} r => (g r).le ?_⟩
  unfold charge
  rw [pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ (hk x)

theorem Can.scale (h : Can C S T f) (v : ∃ k, ∀ x, T x+1 ≤ charge (C.n x) (L x) k) :
    Can C S L f := by
  intro Y E π e b hb g
  obtain ⟨k,hk⟩ := v
  refine rescale (h e hb g) ⟨k,fun y => ?_⟩
  rw [e.n];exact hk _

theorem Can.tiny (h : Can C S T f) (g : Tiny C.n N) (v : ∀ x, T x+1 ≤ (L x+1)*N x) :
    Can C S L f := by
  obtain ⟨k,hk⟩ := g
  exact h.scale ⟨k,fun x => (v x).trans (Nat.mul_le_mul_left _ (hk x))⟩

theorem Can.factor (h : Can C S T f) (k : ℕ) (v : ∀ x, T x ≤ k*L x) :
    Can C S L f := by
  refine h.tiny (Tiny.const _ (k+1)) fun x => ?_
  apply (Nat.succ_le_succ (v x)).trans
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_comm (L x) k];omega

end BOne.Arrays
