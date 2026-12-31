import DD.Tile.Pack
namespace DD.Tile
open Finset

theorem upper_word {n i : ℕ} (hi : i < n) (hn : n ≤ ncell)
    {p q : ℕ → ℕ} (cap : ∀ j < ncell, p j + q j < high)
    (ok : (pad ncell + word ncell p - word ncell q) &&& pad n = pad n) :
    q i ≤ p i := by
  let d : ℕ → ℕ := fun j => high + p j - q j
  have shift : pad ncell + word ncell p = word ncell d + word ncell q := by
    rw [pad_def,word,word,word,word,←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← add_mul,← add_mul]
    have h := cap j (mem_range.mp hj)
    dsimp [d];rw [Nat.sub_add_cancel (by omega)]
  have h : pad ncell + word ncell p - word ncell q = word ncell d := by omega
  rw [h] at ok
  have lo := flagged hi ok
  have ub (j) (hj : j < ncell) : d j < base := by
    have := cap j hj
    have hh := width
    dsimp [d]; omega
  rw [digit_word (hi.trans_le hn) ub] at lo
  have hh := height
  dsimp [d] at lo; omega

def Orthant (x : ℕ → ℝ) := ∀ i, free ≤ i → i < ncell → 0 ≤ x i

theorem Packed.Holds.sound {x : ℕ → ℝ} {v : Packed} {a : ℝ}
    (h : Packed.Holds x v a) (hx : Orthant x) (ok : v.check) : 0 ≤ a := by
  obtain ⟨p,n,pv,nv,c,rfl⟩ := h
  simp only [Packed.check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,pv,nv] at ok
  obtain ⟨⟨cc,lo⟩,hi⟩ := ok
  have cap (j) (hj : j < ncell) := (c j hj).trans_lt cc
  refine sum_nonneg fun i h => ?_
  have ii := mem_range.mp h
  have up := upper_word ii le_rfl cap lo
  by_cases fi : i < free
  · have dn := upper_word fi (by decide) (p := n) (q := p)
      (fun j hj => (Nat.add_comm _ _).trans_lt (cap j hj)) hi
    simp [le_antisymm up dn]
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast up)) (hx _ (le_of_not_gt fi) ii)
end DD.Tile
