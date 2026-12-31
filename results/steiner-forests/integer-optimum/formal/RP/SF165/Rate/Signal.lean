import RP.SF165.Rate.Interface

namespace R65.Rate
open Cfg

theorem segment_ok {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    segment x < 4 ∧ knot (segment x) ≤ x ∧ x ≤ knot (segment x+1) := by
  unfold segment
  split_ifs <;> norm_num [knot] at * <;> repeat' first | constructor | assumption | linarith

theorem segment_mono {x y : ℚ} (h : x ≤ y) : segment x ≤ segment y := by
  unfold segment
  split_ifs <;> first | decide | linarith

theorem knot_step (j : ℕ) (h : j < 4) : 0 < knot (j+1) - knot j := by
  have : ∀ i : Fin 4, 0 < knot (i.val+1) - knot i.val := by decide +kernel
  exact this ⟨j,h⟩

theorem fraction_ok {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ fraction x ∧ fraction x ≤ 1 := by
  obtain ⟨h,hl,hu⟩ := segment_ok hx hx'
  have hp := knot_step _ h
  exact ⟨div_nonneg (sub_nonneg.mpr hl) hp.le,
    (div_le_one hp).mpr (sub_le_sub hu le_rfl)⟩

theorem fraction_mono {x y : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) (h : x ≤ y)
    (he : segment x = segment y) : fraction x ≤ fraction y := by
  unfold fraction
  rw [← he]
  exact div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (knot_step _ (segment_ok hx hx').1).le

theorem knot_identity {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    interpolate knot x = x := by
  unfold interpolate fraction
  rw [div_mul_cancel₀ _ (knot_step _ (segment_ok hx hx').1).ne']
  ring

def Gridded (h : ℕ → ℚ) :=
  ∀ i j : Fin 5, i.val ≤ j.val → h i.val ≤ h j.val
instance (h : ℕ → ℚ) : Decidable (Gridded h) := by unfold Gridded; infer_instance

theorem fee_mono : Gridded fee := by decide +kernel
theorem bit_mono : Gridded (fun i => bit (i != 0)) := by decide +kernel

theorem interpolate_cell {h : ℕ → ℚ} (hg : Gridded h) {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    h (segment x) ≤ interpolate h x ∧ interpolate h x ≤ h (segment x+1) := by
  obtain ⟨hl,hu⟩ := fraction_ok hx hx'
  have hb := (segment_ok hx hx').1
  have h₁ := hg ⟨segment x,by omega⟩ ⟨segment x + 1,by omega⟩ (Nat.le_succ _)
  simp only at h₁
  unfold interpolate
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hl (sub_nonneg.mpr h₁))
  · linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₁)]

theorem interpolate_mono {h : ℕ → ℚ} (hg : Gridded h) {x y : ℚ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    interpolate h x ≤ interpolate h y := by
  have hx' := hxy.trans hy
  have hy' := hx.trans hxy
  have hi := (segment_ok hx hx').1
  have hj := (segment_ok hy' hy).1
  rcases (segment_mono hxy).eq_or_lt with he | hs
  · have ht := fraction_mono hx hx' hxy he
    have h₁ := hg ⟨segment x,by omega⟩ ⟨segment x+1,by omega⟩ (Nat.le_succ _)
    unfold interpolate
    rw [← he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h₁))
  have h₁ := hg ⟨segment x+1,by omega⟩ ⟨segment y,by omega⟩ hs
  exact (interpolate_cell hg hx hx').2.trans (h₁.trans (interpolate_cell hg hy' hy).1)

theorem offer_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    offer x ≤ offer y := interpolate_mono fee_mono hx hxy hy

theorem ramp_mono {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ramp x ≤ ramp y := interpolate_mono bit_mono hx hxy hy

theorem signal_bounds (miss : Bool) (j : Index) :
    let g := signal miss j
    0 ≤ g.allow ∧ g.allow ≤ g.hazard ∧ g.hazard ≤ Q ∧
    0 ≤ bit g.sendB ∧ bit g.sendB ≤ bit g.notify ∧ bit g.notify ≤ 1 ∧
    g.send = (!miss && g.sendB) ∧ (miss = true → g.allow = 0) := by
  revert miss j
  decide +kernel

theorem endpoints : offer 0 = 0 ∧ offer 1 = Q ∧ ramp 0 = 0 ∧ ramp 1 = 1 := by decide +kernel

variable {k : Kind} {s f : ℚ} {miss pr : Bool}

theorem Profile.range (P : Profile k s f miss) (j : Index) :
    let z := P.act j
    0 ≤ z.v ∧ z.v ≤ vmax ∧ 0 ≤ z.vt ∧ z.vt ≤ z.v ∧
    -5 ≤ z.K ∧ z.K ≤ 5 ∧ -5 ≤ z.D ∧ z.D ≤ 5 ∧ -5 ≤ z.N ∧ z.N ≤ 5 := by
  obtain ⟨h₁,h₂,h₃,_,_,_,h⟩ := P.bounded j
  exact ⟨h₁.trans h₂,h₃,h₁,h₂,h⟩

theorem Profile.at_cap (P : Profile (classify pr s) s f miss) (j : Index) (hs : s = R) :
    (P.act j).v = 0 := by
  apply (P.bounded j).2.2.2.1
  rw [hs]
  cases pr <;> decide +kernel

end R65.Rate
