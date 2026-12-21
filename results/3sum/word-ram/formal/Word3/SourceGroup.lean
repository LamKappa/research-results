import Word3.BucketBuild
import Word3.Collision

/-! Values have bounded signed representatives. A dictionary query
outside the represented range is rejected before translating the key. -/
set_option autoImplicit false
namespace Word3.Source
open Trie.Batch Grouped Carry

variable {l M : ℕ} {v f : Fin l → ℤ} {a : ℤ}

def key (M : ℕ) (v : Fin l → ℤ) (i : ℕ) := shifted M (Instance.pad v i)

theorem pad_hit (v : Fin l → ℤ) (i : Fin l) : Instance.pad v i.val = v i := by
  simp [Instance.pad,i.isLt]

theorem single (hv : ∀ i, (v i).natAbs ≤ M) (ha : a.natAbs ≤ M) (i : Fin l) :
    key M v i.val = shifted M a ↔ v i = a := by
  rw [key,pad_hit]
  have := shifted_eq (hv i)
  have := shifted_eq ha
  omega

theorem amount_eq (hv : ∀ i, (v i).natAbs ≤ M) (ha : a.natAbs ≤ M) :
    amount l (key M v) (Instance.pad f) 0 (shifted M a) = mass v f a := by
  unfold amount mass
  exact Finset.sum_congr rfl fun i _ => by simp [single hv ha,pad_hit]

def position (v : Fin l → ℤ) (a : ℤ) : ℤ :=
  match representative v a with
  | none => 0
  | some i => (i.val:ℤ)+1

theorem earliest_eq (hv : ∀ i, (v i).natAbs ≤ M) (ha : a.natAbs ≤ M) :
    earliest l (key M v) 0 (shifted M a) = position v a := by
  have hh : List.range' 0 l = (List.finRange l).map Fin.val := by
    rw [← List.range_eq_range']
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp
  have e : (fun i : ℕ => key M v i == shifted M a) ∘ Fin.val =
      (fun i : Fin l => v i == a) := by
    funext i
    simp [single hv ha]
  unfold earliest position representative
  rw [Nat.sub_zero,hh,List.find?_map,e]
  cases (List.finRange l).find? (fun i => v i == a) <;> rfl

theorem primary (v : Fin l → ℤ) (i : Fin l) :
    position v (v i) = (i.val:ℤ)+1 ↔ i ∈ Collision.primaries v := by
  simp only [Collision.primaries,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,position]
  cases representative v (v i) with
  | none => simp;omega
  | some j => simp [Fin.ext_iff]

theorem position_present : 0 < position v a ↔ a ∈ keys v := by
  unfold position
  cases e : representative v a with
  | none =>
    have h : a ∉ keys v := by
      intro hv
      obtain ⟨i,hi,_⟩ := rep_ok hv
      rw [e] at hi;contradiction
    simp [h]
  | some i =>
    exact iff_of_true (by dsimp;omega) (mem_keys.mpr ⟨i,by simpa using List.find?_some e⟩)

theorem weight_le {W : ℕ} (hw : ∀ i, (f i).natAbs ≤ W) :
    (mass v f a).natAbs ≤ l*W := by
  have q : (Finset.univ : Finset (Fin l)).card = l := by simp
  conv_rhs => rw [← q]
  apply Word3.Zero.sum_bound
  intro i _
  split
  · exact hw i
  · exact Nat.zero_le _

end Word3.Source
