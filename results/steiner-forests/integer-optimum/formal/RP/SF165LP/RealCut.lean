import RP.SF167.BothOpt
import RP.SF167.Support

/-!
The manuscript puts an upper bound of one on the original edge variables.
Clip a rational minimizer for the nonnegative cut LP and keep both minima.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical

variable {V E D : Type} [Fintype E] (g : Net V E D)

def CutPoint (x : E → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ l : V → Bit, g.sig l ≠ 0 → 1 ≤ ∑ i, (g.cap l i:ℝ)*x i

def cutBox : Set ℝ :=
  {c | ∃ x : E → ℝ, CutPoint g x ∧ (∑ i, (g.cost i:ℝ)*x i)=c}

theorem cutBox_subset : cutBox g ⊆ Solver.cutValues g := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,fun i => (hx.1 i).1,hx.2,rfl⟩

theorem cast_cutPoint {x : E → ℚ} :
    CutPoint g (fun i => (x i:ℝ)) ↔ g.Covers ∅ x ∧ ∀ i, x i ≤ 1 := by
  rw [Solver.cut_iff]
  constructor
  · intro h
    refine ⟨⟨fun i => (h.1 i).1,h.2⟩,fun i => ?_⟩
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_one]
    exact (h.1 i).2
  rintro ⟨⟨hn,hc⟩,hu⟩
  refine ⟨fun i => ⟨hn i,?_⟩,hc⟩
  have hh := (Rat.cast_le (K:=ℝ)).mpr (hu i)
  rwa [Rat.cast_one] at hh

theorem clip_covers {x : E → ℚ} (h : g.Covers ∅ x) :
    g.Covers ∅ (fun i => min (x i) 1) := by
  have h0 (i) : 0 ≤ min (x i) 1 := le_min (h.nn i) zero_le_one
  refine ⟨h0,?_⟩
  intro l hl hd
  by_cases ht : ∃ i, g.jump l i ≠ 0 ∧ 1 ≤ x i
  · obtain ⟨i,hi,hx⟩ := ht
    have he : 1 = g.cap l i * min (x i) 1 := by simp [Net.cap,hi,min_eq_right hx]
    exact he.trans_le (single_le_sum (f:=fun j => g.cap l j * min (x j) 1)
      (fun j _ => mul_nonneg (g.cap_nn _ _) (h0 _)) (mem_univ i))
  refine (h.cut l hl hd).trans_eq (sum_congr rfl ?_)
  intro i _
  by_cases hi : g.jump l i = 0
  · simp [Net.cap,hi]
  have hx : x i ≤ 1 := le_of_not_ge (fun hu => ht ⟨i,hi,hu⟩)
  rw [min_eq_left hx]

theorem bounded_cut_min [Fintype V] [DecidableEq V] [DecidableEq E] (hg : g.possible) :
    ∃ x : E → ℚ, g.Covers ∅ x ∧ (∀ i, x i ≤ 1) ∧
      IsLeast (cutBox g) (g.value x:ℝ) ∧
      IsLeast (Solver.cutValues g) (g.value x:ℝ) := by
  obtain ⟨x,hx,hm⟩ := Solver.cut_min g hg
  let y := fun i => min (x i) 1
  have hy : g.Covers ∅ y := clip_covers g hx
  have hu (i) : y i ≤ 1 := min_le_right _ _
  have hb : (g.value y:ℝ) ∈ cutBox g := by
    refine ⟨fun i => y i,(cast_cutPoint g).mpr ⟨hy,hu⟩,?_⟩
    simp only [Net.value,Rat.cast_sum,Rat.cast_mul]
  have hs : (g.value y:ℝ) ≤ (g.value x:ℝ) :=
    Rat.cast_le.mpr (LP.monotone (fun i => min_le_left _ _))
  have ht : IsLeast (Solver.cutValues g) (g.value y:ℝ) :=
    ⟨cutBox_subset g hb,fun _ h => hs.trans (hm.2 h)⟩
  exact ⟨y,hy,hu,⟨hb,fun _ h => ht.2 (cutBox_subset g h)⟩,ht⟩

theorem paid_cut_iff [DecidableEq E] (H : Finset E) :
    CutPoint g (fun i => (paidBits H i:ℝ)) ↔ g.serves H := by
  rw [cast_cutPoint]
  constructor
  · rintro ⟨hx,_⟩
    apply g.serves_iff.mpr
    intro l hl
    by_contra hn
    have hzero (i) : g.cap l i * paidBits H i = 0 := by
      by_cases hi : i ∈ H
      · simp [Net.cap,Net.jump,hl i hi]
      simp [paidBits,hi]
    have hc := hx.cut l (by simp [Net.closed]) hn
    simp only [hzero,sum_const_zero] at hc
    norm_num at hc
  intro h
  refine ⟨g.covers_true (by simpa [Net.completes] using h),?_⟩
  intro i
  unfold paidBits
  split <;> norm_num

variable {n : ℕ} (a : R67.Input.Instance n)

theorem same_cutPoint (x : a.ID → ℝ) : CutPoint a.core x ↔ CutPoint a.graph x := by
  constructor
  · exact fun h => ⟨h.1,fun l hl => h.2 (fun i => l i.val) hl⟩
  intro h
  refine ⟨h.1,?_⟩
  intro l hl
  rw [← a.same_cap]
  exact h.2 _ (by rw [a.same_sig];exact hl)

theorem same_cutBox : cutBox a.core = cutBox a.graph := by
  ext c
  constructor
  · rintro ⟨x,hx,hc⟩
    exact ⟨x,(same_cutPoint a x).mp hx,hc⟩
  rintro ⟨x,hx,hc⟩
  exact ⟨x,(same_cutPoint a x).mpr hx,hc⟩

end
end R65.Journal
