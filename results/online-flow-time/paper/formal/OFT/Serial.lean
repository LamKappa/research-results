module

public import OFT.Model
public import OFT.Tail

/-! Consecutive service on one machine, including zero placeholders.
The total service at a common clock is computed exactly. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

def NatTime (x : ℝ) : Prop := ∃ k : ℕ, x = k

namespace NatTime
variable {x y : ℝ}

@[simp] theorem nat (k : ℕ) : NatTime k := ⟨k,rfl⟩
@[simp] theorem zero : NatTime 0 := ⟨0,by simp⟩
@[simp] theorem one : NatTime 1 := ⟨1,by simp⟩
theorem nn (hx : NatTime x) : 0 ≤ x := by obtain ⟨k,rfl⟩ := hx; positivity
theorem add (hx : NatTime x) (hy : NatTime y) : NatTime (x+y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy
  exact ⟨k+l,by simp⟩
theorem sub (hx : NatTime x) (hy : NatTime y) (h : y ≤ x) : NatTime (x-y) := by
  obtain ⟨k,rfl⟩ := hx; obtain ⟨l,rfl⟩ := hy
  exact ⟨k-l,(Nat.cast_sub (by exact_mod_cast h)).symm⟩
theorem sum {ι : Type} {w : ι → ℝ} {S : Finset ι} (h : ∀ i ∈ S, NatTime (w i)) :
    NatTime (∑ i ∈ S, w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem min (hx : NatTime x) (hy : NatTime y) : NatTime (min x y) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]
end NatTime

def piece (s p t : ℝ) : ℝ := min (max (t-s) 0) p

namespace piece
variable {s p t u : ℝ}

theorem nn (hp : 0 ≤ p) : 0 ≤ piece s p t := le_min (le_max_right ..) hp
theorem le : piece s p t ≤ p := min_le_right ..
theorem mono (s p : ℝ) : Monotone (piece s p) :=
  fun _ _ h => min_le_min (max_le_max (sub_le_sub_right h s) le_rfl) le_rfl
theorem speed (s p : ℝ) (h : t ≤ u) : piece s p u - piece s p t ≤ u - t := by
  unfold piece
  rw [min_def,min_def,max_def,max_def]; split_ifs <;> linarith
theorem start (hp : 0 ≤ p) (h : t ≤ s) : piece s p t = 0 := by
  rw [piece,max_eq_right (sub_nonpos.mpr h),min_eq_left hp]
theorem done (h : s+p ≤ t) : piece s p t = p :=
  min_eq_right ((show p ≤ t-s by linarith).trans (le_max_left ..))
theorem hits (hp : 0 < p) : piece s p t = p ↔ s+p ≤ t := by
  refine ⟨?_,done⟩
  intro h
  unfold piece at h
  have e := le_max_iff.mp (min_eq_right_iff.mp h)
  rcases e with e|e <;> linarith
theorem natural (hs : NatTime s) (hp : NatTime p) (ht : NatTime t) :
    NatTime (piece s p t) := by
  rcases le_total t s with h|h
  · rw [start hp.nn h]; exact NatTime.zero
  · rw [piece,max_eq_left (sub_nonneg.mpr h)]
    exact (ht.sub hs h).min hp

theorem split (s t : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    piece s p t + piece (s+p) q t = piece s (p+q) t := by
  unfold piece
  rw [min_def,min_def,min_def,max_def,max_def]
  split_ifs <;> linarith

end piece

section Serial
variable {ι : Type} [LinearOrder ι]

def prior (S : Finset ι) (p : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ S with j < i, p j

theorem prior_nn {S : Finset ι} {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (i : ι) :
    0 ≤ prior S p i := sum_nonneg fun j _ => hp j

theorem prior_nat {S : Finset ι} {p : ι → ℝ} (hp : ∀ j, NatTime (p j)) (i : ι) :
    NatTime (prior S p i) := NatTime.sum fun j _ => hp j

theorem prior_le {S : Finset ι} {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) {i : ι} (hi : i ∈ S) :
    prior S p i + p i ≤ ∑ j ∈ S, p j := by
  rw [prior,add_comm,← sum_insert (by simp : i ∉ S.filter (· < i))]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset hi (filter_subset ..)) fun j _ _ => hp j

theorem serial_sum (S : Finset ι) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (t : ℝ) :
    ∑ i ∈ S, piece (prior S p i) (p i) t = piece 0 (∑ i ∈ S, p i) t := by
  classical
  induction S using Finset.strongInductionOn
  next S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,piece]
    let i := S.max' h
    have hi : i ∈ S := S.max'_mem h
    have hmax (j : ι) (hj : j ∈ S) : j ≤ i := le_max' S _ hj
    have hlast : prior S p i = ∑ j ∈ S.erase i, p j := by
      unfold prior
      refine sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp only [mem_filter,mem_erase]
      exact ⟨fun e => ⟨e.2.ne,e.1⟩,fun e => ⟨e.2,lt_of_le_of_ne (hmax j e.2) e.1⟩⟩
    have hrest (j : ι) (hj : j ∈ S.erase i) : prior S p j = prior (S.erase i) p j := by
      unfold prior
      refine sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [mem_filter,mem_erase]
      have hji := hmax j (mem_erase.mp hj).2
      exact ⟨fun e => ⟨⟨(e.2.trans_le hji).ne,e.1⟩,e.2⟩,fun e => ⟨e.1.2,e.2⟩⟩
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ p hi,hlast]
    rw [sum_congr rfl (fun j hj => congrArg (fun x => piece x (p j) t) (hrest j hj)),
      ih _ (erase_ssubset hi)]
    simpa using piece.split 0 t (sum_nonneg (s:=S.erase i) (fun j _ => hp j)) (hp i)
end Serial
end OFT
