import RP.Exact.Codec

/-! Uniform polynomial bounds on a family. All exponents are chosen
before a member of the family. A change of context may add a bounded
amount of data or restrict the admissible inputs. -/
namespace Tempo

def Small {I : Type} (s f : I → ℕ) := ∃ e : ℕ, ∀ i, f i ≤ (s i + 2)^e

namespace Small
variable {I J : Type} {s f g h t : I → ℕ}

theorem refl (s : I → ℕ) : Small s s := ⟨1,by intro i;rw [pow_one];omega⟩

theorem const (s : I → ℕ) (a : ℕ) : Small s (fun _ => a) :=
  ⟨a,fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) a)⟩

theorem mono (hf : Small s f) (hle : ∀ i,g i ≤ f i) : Small s g := by
  obtain ⟨n,hn⟩ := hf
  exact ⟨n,fun i => (hle i).trans (hn i)⟩

theorem mul (hf : Small s f) (hg : Small s g) :
    Small s fun i => f i * g i := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,fun i => (Nat.mul_le_mul (hk i) (hl i)).trans_eq (pow_add ..).symm⟩

theorem add (hf : Small s f) (hg : Small s g) :
    Small s fun i => f i + g i := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨max k l+1,fun i => ?_⟩
  have he := (hk i).trans (Nat.pow_le_pow_right (by omega) (le_max_left k l))
  have ho := (hl i).trans (Nat.pow_le_pow_right (by omega) (le_max_right k l))
  rw [pow_succ]
  exact (show f i+g i ≤ (s i+2)^max k l * 2 by omega).trans
    (Nat.mul_le_mul_left _ (by omega))

theorem pow (hf : Small s f) (k : ℕ) :
    Small s fun i => f i ^ k := by
  obtain ⟨l,hl⟩ := hf
  exact ⟨l*k,fun i => (Nat.pow_le_pow_left (hl i) k).trans_eq (pow_mul ..).symm⟩

theorem pull (hf : Small s f) (j : J → I) :
    Small (fun b => s (j b)) (fun b => f (j b)) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k, fun b => hk (j b)⟩

theorem trans (hf : Small s f) (hg : Small f g) : Small s g := by
  obtain ⟨k,hk⟩ := hg
  exact ((hf.add (const _ 2)).pow k).mono hk

theorem both (hf : Small s f) (hg : Small s g) : Small s (fun i => max (f i) (g i)) :=
  (hf.add hg).mono (by intros;omega)

theorem extend {p : I → Prop} (hf : Small (fun i : Subtype p => s i) (fun i => f i))
    (hg : Small (fun i : Subtype (fun j => ¬p j) => s i) (fun i => f i)) : Small s f := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b,fun i => ?_⟩
  by_cases h : p i
  · exact (ha ⟨i,h⟩).trans (Nat.pow_le_pow_right (by dsimp;omega) (le_max_left ..))
  exact (hb ⟨i,h⟩).trans (Nat.pow_le_pow_right (by dsimp;omega) (le_max_right ..))

end Small
end Tempo
