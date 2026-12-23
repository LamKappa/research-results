module

public import OFT.Grid

/-! A generic offline construction from disjoint service windows.
Jobs need not be sequenced in order of their release times. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} {r p s : ι → ℝ}

def Apart (p s : ι → ℝ) :=
  ∀ i j, i ≠ j → s i + p i ≤ s j ∨ s j + p j ≤ s i

def packed (p s : ι → ℝ) : Run ι := ⟨fun i => piece (s i) (p i),fun i => s i + p i⟩

theorem Apart.cap (hp : ∀ i, 0 < p i) (h : Apart p s)
    (S : Finset ι) (a b : ℝ) (hab : a ≤ b) :
    ∑ i ∈ S, (piece (s i) (p i) b - piece (s i) (p i) a) ≤ b-a := by
  induction S using Finset.strongInductionOn generalizing a b
  next S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty];exact sub_nonneg.mpr hab
    obtain ⟨j,hj,hm⟩ := S.exists_max_image s he
    have he' (i : ι) (hi : i ∈ S.erase j) : s i+p i ≤ s j := by
      refine (h i j (mem_erase.mp hi).1).resolve_right ?_
      exact not_le.mpr ((hm i (mem_erase.mp hi).2).trans_lt (lt_add_of_pos_right _ (hp j)))
    rw [←sum_erase_add _ _ hj]
    let t := min b (max a (s j))
    have ht : a ≤ t := le_min hab (le_max_left ..)
    have ht' : t ≤ b := min_le_left ..
    have hsame (i : ι) (hi : i ∈ S.erase j) :
        piece (s i) (p i) b = piece (s i) (p i) t := by
      unfold t
      rcases min_choice b (max a (s j)) with e|e
      · rw [e]
      · have h1 := (he' _ hi).trans (le_max_right a _)
        rw [e,piece.done h1,piece.done (h1.trans (e.ge.trans ht'))]
    have heq : piece (s j) (p j) a = piece (s j) (p j) t := by
      rcases le_total (s j) a with h|h
      · rw [show t = a by simp [t,max_eq_left h,min_eq_right hab]]
      · rw [piece.start (hp j).le h,piece.start (hp j).le
          (show t ≤ s j by simp [t,max_eq_right h])]
    have hv := sum_congr (s₁:=S.erase j) rfl fun i hi =>
      congrArg (· - piece (s i) (p i) a) (hsame i hi)
    rw [hv,heq]
    exact (add_le_add (ih _ (erase_ssubset hj) a t ht) (piece.speed _ _ ht')).trans_eq (by ring)

variable [Fintype ι]

theorem Apart.feasible (h : Apart p s) (hr : ∀ i, 0 ≤ r i) (hp : ∀ i, 0 < p i)
    (hs : ∀ i, r i ≤ s i) : Feasible r p (packed p s) :=
  ⟨hr,hp,fun i _ he => piece.start (hp i).le (he.trans (hs i)),fun _ => piece.mono _ _,
    fun _ _ => piece.le,fun _ _ he => h.cap hp univ _ _ he,fun i _ => piece.hits (hp i)⟩

theorem packed_slots (h : Feasible r p (packed p s)) (hp : ∀ i, NatTime (p i))
    (hs : ∀ i, NatTime (s i)) : (packed p s).Slots :=
  h.slots (fun i _ ht => piece.natural (hs i) (hp i) ht)

end OFT
