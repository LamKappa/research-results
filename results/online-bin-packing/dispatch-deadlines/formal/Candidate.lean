import OBP
import EF.Sharp
import EF.Threshold
import EF.Minima
import EF.Minimum
import BF.Sharp
import Param.Sharp

/-! This module adds structural results to the real-time OBP-DD model, including
the exact Best-Fit and Earliest-Fit bounds, occupancy conditions for First-Fit optimality,
sharp thresholds for small-item policies and minimum-size bucketing, and the
ordinary-packing criterion for fixed pairwise size comparisons. -/
namespace OBP.EF

theorem exact_EF {A : Online} (h : IsEF A) (r : ℝ) :
    (Guarantee A r 0 ↔ 7/3 ≤ r) ∧ ((∃ C, Guarantee A r C) ↔ 7/3 ≤ r) := by
  have necessary {C : ℝ} (hr : Guarantee A r C) : 7/3 ≤ r := by
    by_contra! h'
    obtain ⟨xs,hv,_,hx⟩ := (sharp.2 A h).2 r C 0 h'
    exact hx.not_ge (hr xs hv)
  have sufficient (hr : 7/3 ≤ r) : Guarantee A r 0 := by
    intro xs hv
    linarith only [(sharp.2 A h).1 xs hv,
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (opt xs))]
  exact ⟨⟨necessary,sufficient⟩,⟨fun ⟨_,g⟩ => necessary g,fun hr => ⟨0,sufficient hr⟩⟩⟩

theorem exact_tested {A : Online} (h : ∀ xs, Valid xs → 7*(cost A xs:ℝ) ≤ 16*opt xs)
    (r : ℝ) :
    (Guarantee A r 0 ↔ 16/7 ≤ r) ∧ ((∃ C, Guarantee A r C) ↔ 16/7 ≤ r) := by
  have sufficient (hr : 16/7 ≤ r) : Guarantee A r 0 := by
    intro xs hv
    linarith only [h xs hv,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) (opt xs))]
  exact ⟨⟨no_smaller,sufficient⟩,⟨fun ⟨_,g⟩ => no_smaller g,fun hr => ⟨0,sufficient hr⟩⟩⟩

theorem exact_three {A : Online} (h : Obeys A Three) (r : ℝ) :
    (Guarantee A r 0 ↔ 16/7 ≤ r) ∧ ((∃ C, Guarantee A r C) ↔ 16/7 ≤ r) :=
  exact_tested (three_bound h) r

theorem exact_scales {A : Online} (h : Protected A) (r : ℝ) :
    (Guarantee A r 0 ↔ 16/7 ≤ r) ∧ ((∃ C, Guarantee A r C) ↔ 16/7 ≤ r) :=
  exact_tested (optimal_upper h) r

theorem exact_micro {A : Online} {θ : ℝ} (hθ : 1/3 ≤ θ) (h : Obeys A (Micro θ)) (r : ℝ) :
    (Guarantee A r 0 ↔ 16/7 ≤ r) ∧ ((∃ C, Guarantee A r C) ↔ 16/7 ≤ r) :=
  exact_scales (micro_protected hθ h) r

theorem minimum_classes :
    ((∃ A, Obeys A Classes) ∧ ∀ A, Obeys A Classes → Guarantee A (16/7) 0) ∧
    (∀ p : ℝ, ∃ A, Obeys A (Binary.Two p) ∧ ¬∃ C, Guarantee A (16/7) C) := by
  refine ⟨⟨classes_bound.1,fun _ h => (exact_three (classes_three h) _).1.mpr le_rfl⟩,?_⟩
  intro p
  obtain ⟨A,h,_,bad⟩ := Binary.two_fail p
  refine ⟨A,h,?_⟩
  rintro ⟨C,hC⟩
  obtain ⟨xs,hv,_,hx⟩ := bad C 0
  exact hx.not_ge (hC _ hv)

end OBP.EF


namespace OBP

/-- The benchmark and the two gaps, all in the same real-time model. -/
theorem classification :
    (Lower ∧ Upper) ∧ EF.Sharp ∧ ((∃ A, BF.IsBF A) ∧ BF.Upper ∧ BF.Lower) ∧
      EF.Batch.Criterion :=
  ⟨sharp, EF.sharp, ⟨BF.exists_bf,BF.upper,BF.lower⟩, EF.Batch.criterion⟩

end OBP

namespace OBP.EF

/-- Distinguish a genuine ratio gap from failure to attain the boundary. -/
def GapAbove (A : Online) : Prop :=
  ∃ r : ℝ, 16/7 < r ∧ ∀ (C : ℝ) (m : ℕ),
    ∃ xs, Valid xs ∧ m ≤ opt xs ∧ r*(opt xs:ℝ)+C < cost A xs

private theorem amplify {A : Online} (c o : ℕ) (ho : 0 < o) (hd : 16*o < 7*c)
    (copies : ∀ n : ℕ, ∃ xs, Valid xs ∧ opt xs=n*o ∧ cost A xs=n*c) : GapAbove A := by
  have den : 0 < (o:ℝ) := by exact_mod_cast ho
  have dg : 16*(o:ℝ)+1 ≤ 7*c := by exact_mod_cast (show 16*o+1 ≤ 7*c by omega)
  let r : ℝ := 16/7 + 1/(14*o)
  have eq : r*o = (16/7)*(o:ℝ)+1/14 := by unfold r; field_simp
  refine ⟨r,lt_add_of_pos_right _ (by positivity),?_⟩
  intro C m
  obtain ⟨n,hn⟩ := exists_nat_gt (max (m:ℝ) (14*C))
  obtain ⟨hm,hC⟩ := max_lt_iff.mp hn
  obtain ⟨xs,hv,he,hc⟩ := copies n
  refine ⟨xs,hv,?_,?_⟩
  · rw [he]
    exact (show m ≤ n by exact_mod_cast hm.le).trans (Nat.le_mul_of_pos_right _ ho)
  rw [he,hc,Nat.cast_mul,Nat.cast_mul]
  have slack : r*o+1/14 ≤ (c:ℝ) := by linarith
  linarith only [hC,mul_le_mul_of_nonneg_right slack (Nat.cast_nonneg (α:=ℝ) n)]

theorem cutoff_gap {θ : ℝ} (h : θ < 1/3) : ∃ A, Obeys A (Micro θ) ∧ GapAbove A := by
  obtain ⟨k,e,g⟩ := Switch.grid_exists h
  have act := obeys_make (hybrid_possible θ)
  refine ⟨_,hybrid_micro act,amplify (16*k+121) (7*k+52) (by omega) (by omega) ?_⟩
  intro n
  obtain ⟨xs,hv,he,hc⟩ := Switch.example_counts g n
  exact ⟨xs,hv,by rw [he]; unfold Switch.S Switch.R; ring,
    by rw [hc _ act]; unfold Switch.S Switch.R; ring⟩

theorem two_class_gap (p : ℝ) : ∃ A, Obeys A (Binary.Two p) ∧ GapAbove A := by
  have act := obeys_make (Binary.possible p)
  have step {A c o} (repeatable : Binary.Repeatable A c o) (pos : 0 < o)
      (hd : 16*o < 7*c) : GapAbove A := by
    apply amplify c o pos hd
    intro n
    obtain ⟨xs,_,_,g,f⟩ := Binary.many repeatable n
    exact ⟨xs,g.1,f.exact g.1,g.2.2.2⟩
  refine ⟨_,Binary.two_of_tie act,?_⟩
  rcases lt_or_ge p (249/1000) with hp|hp
  · exact step (Binary.Low.repeatable hp act) (by decide) (by decide)
  exact step (Binary.High.repeatable hp act) (by decide) (by decide)

namespace Batch

/-- Ordinary states are precisely the outcomes on a single simultaneous
batch of point windows. Both lists record the newest bin first. -/
theorem simultaneous {P : Pref} {A : Online} (act : Obeys A (select P))
    (l : List Bag) : Plain P l ↔
      ∃ xs : List Item, Valid xs ∧ (∀ x ∈ xs, x.a = 0 ∧ x.d = 0) ∧
        (A.run xs).map bag = l := by
  constructor
  · intro hp
    let bs := l.map (stamped 0 0)
    have he : bs.map bag = l := by simp [bs,List.map_map,Function.comp_def]
    have cur : ∀ b ∈ bs, ∀ x ∈ b, x.a = 0 ∧ x.d = 0 := by
      intro b hb x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
      obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
      exact ⟨rfl,rfl⟩
    obtain ⟨ys,hy,hb,eq⟩ := replay act le_rfl (Ready.nil A 0) hp bs he
      (fun b h x hx => ⟨(cur b h x hx).1,(cur b h x hx).2.ge⟩)
    refine ⟨ys,hy.1,?_,by simpa [hb,A.nil] using he⟩
    intro x hx
    change x ∈ (ys:Bin) at hx
    rw [eq,Multiset.coe_nil,zero_add] at hx
    have cover (v : List Bin) (hv : ∀ b ∈ v, ∀ y ∈ b, y.a=0 ∧ y.d=0)
        (hm : x ∈ v.sum) : x.a=0 ∧ x.d=0 := by
      induction v with
      | nil => simp at hm
      | cons a v ih =>
        rw [List.sum_cons] at hm
        obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp hv
        exact (Multiset.mem_add.mp hm).elim (h1 x) (ih h2)
    exact cover bs cur hx
  rintro ⟨xs,hv,h0,rfl⟩
  have items (b : Bin) (hb : b ∈ A.run xs) (x : Item) (hx : x ∈ b) : x.a=0 ∧ x.d=0 := by
    apply h0 x
    change x ∈ (xs:Bin)
    rw [← A.contents hv]
    exact Multiset.mem_of_le (FF.subbin hb) hx
  have sim : ∀ b ∈ A.run xs, Here b 0 := by
    intro b hb
    obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero (A.good hv b hb).1
    exact ⟨⟨x,hx,(items _ hb _ hx).1.le⟩,fun y hy => (items _ hb _ hy).2.ge⟩
  have out := projection act hv 0 _ (.refl _) sim
  have eq : (A.run xs).map (view 0) = (A.run xs).map bag := by
    apply List.map_inj_left.mpr
    intro b hb
    unfold view
    rw [through_all (fun x hx => (items _ hb _ hx).1.le)]
  rwa [eq] at out

end Batch
end OBP.EF

namespace OBP
open EF

/-- Version 2. The seven results in paper order. The original classification
and named entry points remain available with their original types. -/
theorem all_results :
    (OBP.Lower ∧ OBP.Upper) ∧
    Batch.Criterion ∧
    ((∀ θ, (∀ A, Obeys A (Micro θ) → ∀ xs, Valid xs →
       (cost A xs : ℝ) ≤ 16/7 * opt xs) ↔ 1/3 ≤ θ) ∧
      (∀ θ : ℝ, θ < 1/3 → ∃ A, Obeys A (Micro θ) ∧ GapAbove A)) ∧
    (((∃ A, Obeys A Classes) ∧ ∀ A, Obeys A Classes → Guarantee A (16/7) 0) ∧
      (∀ p : ℝ, ∃ A, Obeys A (Binary.Two p) ∧ GapAbove A)) ∧
    EF.Sharp ∧ ((∃ A, BF.IsBF A) ∧ BF.Upper ∧ BF.Lower) ∧
    Param.Classification :=
  ⟨OBP.sharp, Batch.criterion, ⟨threshold_absolute, fun _ => cutoff_gap⟩,
    ⟨minimum_classes.1,two_class_gap⟩, EF.sharp, ⟨BF.exists_bf,BF.upper,BF.lower⟩,
    Param.parametric⟩

end OBP
