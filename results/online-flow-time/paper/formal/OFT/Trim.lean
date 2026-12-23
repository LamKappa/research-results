module

public import OFT.Cursor

/-! Consume the certified lower bound inside an actual chain, skipping
any number of early boundaries. The first exposed remainder need not
coincide with an original operation length. -/
@[expose] public section

noncomputable section
namespace OFT

def trim (x : ℝ) : Gaps → Gaps
  | [] => []
  | a::u => if x < a then (a-x)::u else trim (x-a) u

def merge (x : ℝ) (g : Gaps) := x :: trim x g

variable {g u : Gaps} {a x B : ℝ}

theorem trim_pos (hg : Positive g) (x : ℝ) : Positive (trim x g) := by
  induction g generalizing x with
  | nil => exact hg
  | cons d g ih =>
    have hp := (Positive.cons_iff.mp hg).2
    rw [trim]
    split
    · rename_i h
      exact Positive.cons_iff.mpr ⟨sub_pos.mpr h,hp⟩
    · exact ih hp _

theorem trim_nat (hg : Integral g) (hx : NatTime x) : Integral (trim x g) := by
  induction g generalizing x with
  | nil => exact hg
  | cons d g ih =>
    have hd : NatTime d := hg d (by simp)
    have h : Integral g := fun _ hm => hg _ (List.mem_cons_of_mem _ hm)
    rw [trim]
    split
    · rename_i he
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hd.sub hx he.le
      · exact h z hz
    · rename_i he
      exact ih h (hx.sub hd (le_of_not_gt he))

theorem trim_sum (p : Positive g) (hx : 0 ≤ x) :
    (trim x g).sum = max (g.sum-x) 0 := by
  induction g generalizing x with
  | nil => simp [trim,hx]
  | cons d g ih =>
    have hp := (Positive.cons_iff.mp p).2
    rw [trim,List.sum_cons]
    split
    · rename_i h
      rw [List.sum_cons,max_eq_left (by linarith [hp.sum_nonneg] : 0 ≤ d+g.sum-x)]
      ring
    · rename_i h
      rw [ih hp (by linarith)]
      congr 1;ring

theorem trim_len (g : Gaps) (x : ℝ) : (trim x g).length ≤ g.length := by
  induction g generalizing x with
  | nil => exact le_rfl
  | cons d g ih =>
    rw [trim];split
    · simp
    · exact (ih _).trans (Nat.le_succ _)

theorem merge_len (g : Gaps) (hb : a ≤ B) : (merge B (a::g)).length ≤ (a::g).length := by
  rw [merge,trim,ite_eq_right hb.not_gt,List.length_cons,List.length_cons]
  exact Nat.succ_le_succ (trim_len ..)

theorem merge_sum (p : Positive g) (hb : 0 ≤ B) (hu : B ≤ g.sum) :
    (merge B g).sum = g.sum := by
  rw [merge,List.sum_cons,trim_sum p hb,max_eq_left (sub_nonneg.mpr hu)];ring

theorem trim_expose (p : Positive u) (hb : 0 ≤ B) (hu : B < u.sum+a) (v : Gaps) :
    trim B (u ++ a::v) = trim B u ++ (u.sum+a-max B u.sum)::v := by
  induction u generalizing B with
  | nil =>
    simp only [List.sum_nil,zero_add] at hu
    simp [trim,hu,max_eq_left hb]
  | cons d u ih =>
    have hp := (Positive.cons_iff.mp p).2
    rw [List.cons_append,trim,trim,List.sum_cons]
    rw [List.sum_cons] at hu
    by_cases h : B < d
    · rw [ite_eq_left h,ite_eq_left h,max_eq_right (by linarith [hp.sum_nonneg] : B ≤ d+u.sum),
        add_sub_cancel_left];rfl
    · rw [ite_eq_right h,ite_eq_right h,ih hp (by linarith) (by linarith)]
      have he : u.sum+a-max (B-d) u.sum = d+u.sum+a-max B (d+u.sum) := by
        rw [max_def,max_def];split_ifs <;> linarith
      rw [he]

def Cursor.masked (b : Cursor) (B x : ℝ) : Cursor :=
  if x < B then ⟨[],B⟩ else ⟨B::trim B b.pre,b.stop-max B b.pre.sum⟩

theorem Cursor.Fits.mask (p : Positive g) {b : Cursor} (h : b.Fits g x) (hb : 0 < B) :
    (b.masked B x).Fits (merge B g) x := by
  have pp := (p.prefix h.exposed).of_append
  have hu := h.hi
  rw [masked]
  split
  · rename_i he
    exact ⟨List.prefix_append [B] (trim B g),pp.sum_nonneg.trans h.lo,by simpa using he⟩
  · rename_i he
    have hs : (B::trim B b.pre).sum = max B b.pre.sum := by
      rw [List.sum_cons,trim_sum pp hb.le,max_def,max_def];split_ifs <;> linarith
    refine ⟨?_,?_,?_⟩
    · obtain ⟨v,hv⟩ := h.tail
      refine ⟨v,?_⟩
      rw [merge,hv,trim_expose pp hb.le (by rw [←stop_eq];linarith)]
      simp [Cursor.seen]
    · simp only [hs];exact max_le (le_of_not_gt he) h.lo
    · rw [stop_eq]
      simp only [hs,add_sub_cancel]
      linarith

theorem Cursor.mask_current {b : Cursor} (p : Positive g)
    (h : b.Fits g x) (hb : 0 < B) :
    current (merge B g) x = b.masked B x :=
  (h.mask p hb).current_eq (Positive.cons_iff.mpr ⟨hb,trim_pos p _⟩)

end OFT
