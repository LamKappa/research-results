module

public import OFT.Cursor

/-! A job's virtual pieces all have the original release. Extra
indices are zero pieces. Service is projected by clipping cumulative
service at the two endpoints. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

def edge (g : Gaps) (k : ℕ) := (g.take k).sum
def width (g : Gaps) (k : ℕ) := edge g (k+1) - edge g k
def slice (g : Gaps) (x : ℝ) (k : ℕ) := min x (edge g (k+1)) - min x (edge g k)

def Rising (g : Gaps) := g.Pairwise (· ≤ ·)
variable {g : Gaps} {x y : ℝ} {k m : ℕ} {a : Cursor}

theorem width_val (h : k < g.length) : width g k = g[k] := by
  rw [width,edge,edge,List.take_succ_eq_append_getElem h,List.sum_append,List.sum_singleton];ring

theorem width_end (h : g.length ≤ k) : width g k = 0 := by
  simp [width,edge,List.take_of_length_le h,List.take_of_length_le (Nat.le_succ_of_le h)]

theorem edge_mono (hg : Positive g) : Monotone (edge g) := by
  apply monotone_nat_of_le_succ
  intro k
  apply sub_nonneg.mp
  change 0 ≤ width g k
  rcases lt_or_ge k g.length with h|h
  · rw [width_val h];exact (hg _ (List.getElem_mem _)).le
  · rw [width_end h]

theorem edge_nn (hg : Positive g) (k : ℕ) : 0 ≤ edge g k :=
  (hg.prefix (List.take_prefix ..)).sum_nonneg

theorem edge_sum (hg : Positive g) (k : ℕ) : edge g k ≤ g.sum :=
  hg.sum_le (List.take_prefix ..)

theorem slice_zero (hg : Positive g) (k : ℕ) : slice g 0 k = 0 := by
  simp [slice,min_eq_left (edge_nn hg k),min_eq_left (edge_nn hg (k+1))]

theorem slice_mono (hg : Positive g) (k : ℕ) (h : x ≤ y) : slice g x k ≤ slice g y k := by
  have hh := edge_mono hg (Nat.le_succ k)
  unfold slice;simp only [min_def];split_ifs <;> linarith

theorem slice_full (hg : Positive g) (he : edge g (k+1) ≤ x) : slice g x k = width g k := by
  unfold slice width
  rw [min_eq_right he,min_eq_right ((edge_mono hg (Nat.le_succ k)).trans he)]

theorem slice_upper (hg : Positive g) (k : ℕ) (hx : x ≤ g.sum) : slice g x k ≤ width g k :=
  (slice_mono hg k hx).trans_eq (slice_full hg (edge_sum hg _))

theorem slice_sum (hm : g.length ≤ m) (h : 0 ≤ x) (h' : x ≤ g.sum) :
    ∑ k : Fin m, slice g x k.val = x := by
  rw [Fin.sum_univ_eq_sum_range (slice g x)]
  unfold slice
  rw [sum_range_sub (fun k => min x (edge g k))]
  simp [edge,List.take_of_length_le hm,min_eq_left h',min_eq_right h]

theorem Cursor.Fits.index (ha : a.Fits g x) : a.pre.length < g.length := by
  obtain ⟨u,he⟩ := ha.tail
  rw [he];simp

theorem Cursor.Fits.left (ha : a.Fits g x) : edge g a.pre.length = a.pre.sum := by
  obtain ⟨u,he⟩ := ha.tail
  simp [edge,he]

theorem Cursor.Fits.right (ha : a.Fits g x) : edge g (a.pre.length+1) = a.stop := by
  obtain ⟨u,he⟩ := ha.exposed
  have hh : a.pre.length + 1 = a.seen.length := by simp [Cursor.seen]
  rw [hh,edge,←he,List.take_left];rfl

theorem Cursor.Fits.slot_width (ha : a.Fits g x) : width g a.pre.length = a.d := by
  rw [width,ha.left,ha.right,Cursor.stop_eq];ring

theorem Cursor.Fits.gap (ha : a.Fits g x) :
    width g a.pre.length - slice g x a.pre.length = a.stop - x := by
  rw [width,slice,ha.left,ha.right,min_eq_left ha.hi.le,min_eq_right ha.lo];ring

theorem Cursor.Fits.runs (ha : a.Fits g x) (hy : x ≤ y) (he : y ≤ a.stop) :
    slice g y a.pre.length = slice g x a.pre.length + (y-x) := by
  rw [slice,slice,ha.left,ha.right,min_eq_left he,min_eq_left ha.hi.le,
    min_eq_right ha.lo,min_eq_right (ha.lo.trans hy)];ring

/-- In a nondecreasing chain no live successor is shorter than the
residual part of the current operation. -/
theorem Cursor.Fits.smallest (ha : a.Fits g x) (pg : Positive g) (hg : Rising g)
    (hk : slice g x k < width g k) :
    a.stop-x ≤ width g k - slice g x k := by
  have hh : x < edge g (k+1) := lt_of_not_ge fun he => hk.ne (slice_full pg he)
  rcases lt_trichotomy k a.pre.length with e|e|e
  · exact False.elim (hh.not_ge ((edge_mono pg e).trans (ha.left.le.trans ha.lo)))
  · rw [e,ha.gap]
  · have hk' : k < g.length := by
      by_contra! hn
      unfold width at *
      have h := width_end hn
      unfold width at h
      rw [sub_eq_zero.mp h,sub_self] at hk
      simp [slice,sub_eq_zero.mp h] at hk
    have he : x ≤ edge g k := (ha.hi.le.trans ha.right.ge).trans (edge_mono pg e)
    have hgap : a.d ≤ width g k := by
      rw [←ha.slot_width,width_val ha.index,width_val hk']
      exact List.pairwise_iff_getElem.mp hg _ _ _ _ e
    rw [slice,min_eq_left hh.le,min_eq_left he,sub_self,sub_zero,Cursor.stop_eq]
    linarith [ha.lo]

end OFT
