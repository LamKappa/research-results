import RP.Relay.Interpolate

namespace Relay.Box
open Reply
variable {a x y : ℚ} {j k : Reply} {w : Box} {o : Bool} {m : Method}

theorem base_mix (hl : w.legal) (ha : Unit a)
    (hj : w.base o x j) (hk : w.base o y k) :
    w.base o (mix a x y) (between a j k) := by
  obtain ⟨j0,j1,j2,j3,j4,j5,j6,j7⟩ := hj
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩ := hk
  refine ⟨blend ha j0 k0,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e
    have h1 := mixLeft ha (j1 e) (k1 e)
    unfold mix at h1 ⊢
    linarith only [h1]
  · have hu := mixMono ha j2 k2
    simp only [between,mix] at hu ⊢
    linarith only [hu]
  · have hu := mixMono ha j3 k3
    rw [grant_affine]
    simp only [between,mix] at hu ⊢
    linarith only [hu]
  · have hu := mixMono ha j4 k4
    rw [grant_affine]
    have hv := mul_le_mul_of_nonneg_left
      (mixMin (x:=w.grant o x) (y:=w.grant o y) ha p) (slot_nn hl)
    simp only [between,mix] at hu hv ⊢
    linarith only [hu,hv]
  · exact (standard_convex hl ha x y).trans ((mixMono ha j5 k5).trans
      (floor_concave w ha j k))
  · have hu := mixLeft ha j6 k6
    rw [sing_affine]
    unfold mix at *
    linarith only [hu]
  · have hu := mixLeft ha j7 k7
    rw [dbl_affine]
    unfold mix at *
    linarith only [hu]

theorem extra_mix (ha : Unit a) (hj : w.extra m x j) (hk : w.extra m y k) :
    w.extra m (mix a x y) (between a j k) := by
  cases m with
  | basic => exact hj
  | thin =>
    simp only [extra,decide_eq_true_eq] at hj hk ⊢
    rw [sing_affine,dbl_affine]
    refine ⟨mixLeft ha hj.1 hk.1,?_⟩
    have h := mixLeft ha hj.2 hk.2
    unfold mix at h ⊢
    linarith only [h]
  | flat =>
    simp only [extra,decide_eq_true_eq] at hj hk ⊢
    exact (mixLeft ha hj hk).trans (floor_concave w ha j k)
  | slope =>
    simp only [extra,List.all_eq_true,decide_eq_true_eq] at hj hk ⊢
    have claim (z b : ℚ) (hj : w.growth x j z b) (hk : w.growth y k z b) :
        w.growth (mix a x y) (between a j k) z b := by
      unfold growth at hj hk ⊢
      have h := (mixMono ha hj hk).trans (floor_concave w ha j k)
      unfold mix at h ⊢
      linarith only [h]
    intro l hm hs
    exact ⟨claim _ _ (hj _ hm hs).1 (hk _ hm hs).1,claim _ _ (hj _ hm hs).2 (hk _ hm hs).2⟩

theorem mixed_mix (ha : Unit a) (hj : w.mixed j) (hk : w.mixed k) :
    w.mixed (between a j k) := by
  simp only [mixed, Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hj hk ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    have u := mixLeft ha (hj.1.1 i hi) (hk.1.1 i hi)
    simp only [between,roster,mix,div_eq_mul_inv] at u ⊢
    linarith only [u]
  · intro i hi
    have u := mixLeft ha (hj.1.2 i hi).1 (hk.1.2 i hi).1
    have v := mixLeft ha (hj.1.2 i hi).2 (hk.1.2 i hi).2
    simp only [between,three,mix,div_eq_mul_inv] at u v ⊢
    constructor
    · linarith only [u]
    · linarith only [v]
  · have u := mixLeft ha hj.2 hk.2
    simp only [between,mix] at u ⊢
    linarith only [u]

theorem test_mix (hl : w.legal) (ha : Unit a)
    (hj : w.test m o x j) (hk : w.test m o y k) :
    w.test m o (mix a x y) (between a j k) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hj hk ⊢
  exact ⟨⟨base_mix hl ha hj.1.1 hk.1.1, extra_mix ha hj.1.2 hk.1.2⟩,
    mixed_mix ha hj.2 hk.2⟩
end Relay.Box

