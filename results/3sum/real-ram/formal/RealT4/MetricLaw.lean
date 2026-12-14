import RealT4.Metric

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered RealT4.Circuit

structure Valid (g : Grid) (a : Axis) (c : Pt) : Prop where
  cat : Book (deltas g) a
  cell : fine (blocks g) c

variable {g : Grid} {a : Axis} {c p q : Pt} {t : ℝ} {j : ℕ}

theorem Valid.separated (v : Valid g a c) (hp : fine (side g) p) (hq : fine (side g) q) :
    (∃ j < a.1, separates g a c p q j) ↔ value g c p < value g c q := by
  have hx := gap_in false v.cell.1 hp.1 hq.1
  rw [val_lt,← v.cat.less hx]
  exact ⟨fun ⟨_,_,he⟩ => Sep.cut_lt he,
    fun he => Sep.cut_exists he (v.cat.rank_bound _)⟩

theorem forward_eq (hs : separates g a c p q j) (hj : j < a.1) :
    forward g a c p q = raw g a c p q j := by
  rw [forward,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj),ite_eq_left hs]
  exact fun k _ hk => ite_eq_right (fun h => hk (Sep.cut_unique h hs))

theorem Valid.forward_law (v : Valid g a c) (hp : fine (side g) p) (hq : fine (side g) q)
    (h : value g c p < value g c q) :
    0 < forward g a c p q ∧ forward g a c p q ≤ value g c q - value g c p ∧
    value g c q - value g c p ≤ 2*forward g a c p q ∧
    occurs (arms g a) (forward g a c p q) := by
  obtain ⟨j,hj,he⟩ := (v.separated hp hq).mpr h
  rw [forward_eq he hj,raw]
  have hx := gap_in false v.cell.1 hp.1 hq.1
  have hy := gap_in true v.cell.2 hq.2 hp.2
  obtain ⟨hz,h₁,h₂⟩ := v.cat.split hx hy he
  have hsum : arm a (gap g false c.1 p.1 q.1) j + arm a (gap g true c.2 q.2 p.2) j =
      value g c q-value g c p := by
    unfold arm
    rw [← hz,abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h₂.le)]
    unfold value gap
    ring
  have hx' := arm_mem a hx hj
  have hy' := arm_mem a hy hj
  have p₁ := arm_nonneg hx'
  have p₂ := arm_nonneg hy'
  rcases le_total (arm a (gap g false c.1 p.1 q.1) j) (arm a (gap g true c.2 q.2 p.2) j)
    with hl|hr
  · rw [max_eq_right hl]
    exact ⟨by linarith,by linarith,by linarith,hy'⟩
  · rw [max_eq_left hr]
    exact ⟨by linarith,by linarith,by linarith,hx'⟩

theorem Valid.law (v : Valid g a c) (hp : fine (side g) p) (hq : fine (side g) q) :
    let D := dist g a c p q
    let Δ := |value g c q-value g c p|
    0 ≤ D ∧ D ≤ Δ ∧ Δ ≤ 2*D ∧ occurs (arms g a) D := by
  dsimp only
  rcases lt_trichotomy (value g c p) (value g c q) with he|he|he
  · rw [dist,ite_eq_left he,abs_of_nonneg (sub_nonneg.mpr he.le)]
    obtain ⟨hl,hr⟩ := v.forward_law hp hq he
    exact ⟨hl.le,hr⟩
  · rw [dist,he,sub_self,abs_zero]
    simp
  · rw [dist_symm,dist,ite_eq_left he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he.le)]
    obtain ⟨hl,hr⟩ := v.forward_law hq hp he
    exact ⟨hl.le,hr⟩

theorem Valid.dist_le (v : Valid g a c) (hp : fine (side g) p) (hq : fine (side g) q)
    (he : dist g a c p q ≤ t) : value g c q ≤ value g c p+2*t ∧ value g c p ≤ value g c q+2*t := by
  have hm := (v.law hp hq).2.2.1
  have hh := abs_le.mp hm
  constructor <;> linarith

theorem Valid.small_dist (v : Valid g a c) (hp : fine (side g) p) (hq : fine (side g) q)
    (h₁ : value g c p < value g c q+t) (h₂ : value g c q < value g c p+t) :
    dist g a c p q < t :=
  lt_of_le_of_lt (v.law hp hq).2.1 (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem Valid.directed (v : Valid g a c) (hp : fine (side g) p) (hq : fine (side g) q)
    (t : ℝ) :
    (∑ j ∈ Finset.range a.1,
      if separates g a c p q j ∧ raw g a c p q j ≤ t then (1:ℤ) else 0) =
    if value g c p < value g c q ∧ dist g a c p q ≤ t then 1 else 0 := by
  by_cases h : value g c p < value g c q
  · obtain ⟨j,hj,he⟩ := (v.separated hp hq).mpr h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
    · rw [dist,ite_eq_left h,forward_eq he hj]
      simp [he,h]
    · exact fun k _ hk => ite_eq_right (fun a => hk (Sep.cut_unique a.1 he))
  · rw [ite_eq_right (fun z => h z.1)]
    apply Finset.sum_eq_zero
    exact fun i hi => ite_eq_right (fun he => h ((v.separated hp hq).mp
        ⟨i,Finset.mem_range.mp hi,he.1⟩))

end RealT4.Det
