import RP.Ticket.Bundles
namespace Tickets
open Finset R67
variable {I D : Type} [DecidableEq I] [QCode I] [Fintype D] [DecidableEq D] [QCode D]
  {A S : Finset I} {r : I → Mask D} {B : I → Finset (Mask D)} {k m d : ℕ} {i : I}

def skipped (A : Finset I) (B : I → Finset (Mask D)) (z : Page I D) (i : I) : ℚ :=
  if i ∈ filled A B z then 0 else 1

def short (A : Finset I) (B : I → Finset (Mask D)) (l : List (Page I D)) (i : I) : ℚ :=
  (l.map fun z => skipped A B z i).sum

omit [QCode I] [QCode D] in
theorem skipped_bound (hi : i ∈ A) (B : I → Finset (Mask D)) (z : Page I D) :
    skipped A B z i ≤ ∑ w ∈ B i, misses z (i,w) := by
  have h0 : ∀ w ∈ B i, 0 ≤ misses z (i,w) := by
    intro w _
    unfold misses
    split <;> norm_num
  unfold skipped
  split
  · exact sum_nonneg h0
  next h =>
    obtain ⟨w,hw,he⟩ : ∃ w ∈ B i, (i,w) ∉ z.kept := by
      by_contra! hn
      exact h (mem_filter.mpr ⟨hi,hn⟩)
    have ha := single_le_sum h0 hw
    simpa only [misses,ite_eq_right he] using ha

omit [QCode I] [QCode D] in
theorem short_bound (hi : i ∈ A) (B : I → Finset (Mask D)) (l : List (Page I D)) :
    short A B l i ≤ ∑ w ∈ B i,count l (i,w) := by
  induction l with
  | nil => simp [short,count]
  | cons z l ih =>
    simp only [short,count,List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (skipped_bound hi B z) ih

def pages (A : Finset I) (B : I → Finset (Mask D)) (k m d : ℕ) :=
  menu (replicas A B) Prod.snd (k*m) ((m+1)*d)

theorem rate (h : Expansion A r B m) (hf : small A r k) (hd : 0<d)
    (hi : i ∈ A) :
    short A B (pages A B k m d) i ≤ ((pages A B k m d).length : ℚ)/d := by
  have ht := all_subsets (rep_order h hf) (show 0<(m+1)*d by positivity)
  let l := pages A B k m d
  have hb : ∀ w ∈ B i,count l (i,w) ≤ (l.length:ℚ)/↑((m+1)*d) :=
    fun w hw => ht.2.1 (i,w) (rep_mem.mpr ⟨hi,hw⟩)
  apply (short_bound hi B _).trans
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hm : (↑(B i).card : ℚ) ≤ ↑(m+1) := Nat.cast_le.mpr ((h.length _ hi).trans (Nat.le_succ m))
  change (↑(B i).card : ℚ) * _ ≤ (l.length:ℚ)/d
  refine (mul_le_mul_of_nonneg_right hm (by positivity :
    0 ≤ (l.length:ℚ)/↑((m+1)*d))).trans ?_
  push_cast
  field_simp
  exact le_rfl

theorem packed (h : Expansion A r B m) (hf : small A r k) (hd : 0<d) :
    let l := pages A B k m d
    l.length=steps (replicas A B).card ((m+1)*d) ∧
    l.length≤1+A.card*m*(2*((m+1)*d))^2 ∧
    (∀ i ∈ A,short A B l i ≤ (l.length:ℚ)/d) ∧
    ∀ z ∈ l, filled A B z ⊆ A ∧
      (∀ i ∈ filled A B z, (tags A B z i).card ≤ m*width (k*m) (2*((m+1)*d)) ∧
        ∀ j ∈ tags A B z i,r i j ≠ 0) ∧
      ∀ S ⊆ filled A B z, R67.Port.Resolves (S.biUnion (tags A B z)) (S.biUnion B) := by
  intro l
  have he : l.length=steps (replicas A B).card ((m+1)*d) := schedule_length ..
  refine ⟨he,?_,fun _ hi => rate h hf hd hi,?_⟩
  · rw [he]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (rep_size h)) _
  intro z hz
  have hu := schedule_useful (field_width (rep_order h hf)) _ ((m+1)*d) z hz
  exact ⟨filter_subset ..,fun _ hi => tags_order h hu hi,fun _ hs => together hu hs⟩

end Tickets
