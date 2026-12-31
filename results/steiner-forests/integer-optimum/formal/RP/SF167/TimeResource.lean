import RP.SF167.TimeOriginal
import RP.Tempo.Five
namespace Tempo
open QCode
/-- The programs simulate the very same function on all inputs. Unit
counts are independent of input magnitudes. Binary time includes both
tape transfers as well as all execution in the middle. -/
structure Resource {I : Type} (size bits : I → ℕ) (x y : I → Word) : Prop where
  rational : ∃ p : Program, ∃ k : ℕ, ∀ i,
    (p.run .cells (x i)).1=y i ∧ (p.run .cells (x i)).2 ≤ (size i+2)^k
  binary : ∃ p : Stack.Cmd, ∃ k : ℕ, ∀ i,
    Stack.Complete p (Stack.encode (x i)) (Stack.encode (y i))
      (min ((bits i+2)^k) (((Stack.encode (x i)).length+2)^k))

theorem measure (x : Word) :
    Scale.limbs.size x ≤ (Stack.encode x).length ∧
    (Stack.encode x).length ≤ 6*Scale.limbs.size x+1 := by
  rw [Stack.encode,Bin.Cell.length]
  have h := Bin.amount_word x
  have he := Bin.size_word x
  unfold Bin.length at *
  omega

theorem by_word {I : Type} {s : I → Scale → ℕ} {x y : I → Word}
    (hx : ∀ m : Scale,Small (fun i => s i m) (fun i => m.size (x i)))
    (hf : ∀ m,Fast m x y) :
    Resource (fun i => s i .cells) (fun i => s i .limbs) x y := by
  constructor
  · obtain ⟨p,h,e⟩ := hf .cells
    obtain ⟨k,hk⟩ := (hx .cells).trans e
    exact ⟨p,k,fun i => ⟨h i,hk i⟩⟩
  obtain ⟨p,k,hk⟩ := Stack.bit_simulation (hf .limbs)
  obtain ⟨d,hd⟩ := ((hx .limbs).add (Small.const _ 2)).pow k
  refine ⟨p,max k d,fun i => Stack.more (hk i) (le_min ?_ ?_)⟩
  · exact (hd i).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (measure (x i)).1 2) k).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left ..))

end Tempo
