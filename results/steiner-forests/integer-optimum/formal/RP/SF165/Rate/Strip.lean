import RP.SF165.Rate.Affine

/-! The hinges are at q=f and 2q=1+f. An interval on either side of
each hinge has a single affine formula, including the boundary. -/
namespace R65.Rate

variable {m : W3} {f q : Three ℚ}

theorem W3.max_le (hm : m.Good) {f g : Three ℚ} {u v : ℚ}
    (hu : u ≤ m.avg f) (hv : v ≤ m.avg g) :
    max u v ≤ m.avg (fun i => max (f i) (g i)) :=
  max_le_iff.mpr ⟨hu.trans (m.avg_mono hm (fun _ => le_max_left _ _)),
    hv.trans (m.avg_mono hm (fun _ => le_max_right _ _))⟩

theorem W3.min_ge (hm : m.Good) {f g : Three ℚ} {u v : ℚ}
    (hu : m.avg f ≤ u) (hv : m.avg g ≤ v) :
    m.avg (fun i => min (f i) (g i)) ≤ min u v :=
  le_min ((m.avg_mono hm (fun _ => min_le_left _ _)).trans hu)
    ((m.avg_mono hm (fun _ => min_le_right _ _)).trans hv)

def Strip (f q : Three ℚ) :=
  ((∀ i, q i ≤ f i) ∨ (∀ i, f i ≤ q i)) ∧
  ((∀ i, 2*q i-1 ≤ f i) ∨ (∀ i, f i ≤ 2*q i-1))

theorem Strip.first (hs : Strip f q) (hm : m.Good) :
    m.avg (fun i => min (q i) (f i)) = min (m.avg q) (m.avg f) := by
  rcases hs.1 with h|h
  · simp only [min_eq_left (m.avg_mono hm h),fun i => min_eq_left (h i)]
  simp only [min_eq_right (m.avg_mono hm h),fun i => min_eq_right (h i)]

theorem Strip.back (hs : Strip f q) (hm : m.Good) :
    m.avg (fun i => Rate.back (f i) (q i)) = Rate.back (m.avg f) (m.avg q) := by
  unfold Rate.back
  rcases hs.2 with h|h
  · have he := m.avg_mono hm (f:=fun i => 2*q i-1) h
    simp only [W3.avg_sub,W3.avg_mul,W3.avg_const hm] at he
    simp only [min_eq_left he,fun i => min_eq_left (h i),
      W3.avg_sub,W3.avg_mul,W3.avg_const hm]
  have he := m.avg_mono hm (g:=fun i => 2*q i-1) h
  simp only [W3.avg_sub,W3.avg_mul,W3.avg_const hm] at he
  simp only [min_eq_right he,fun i => min_eq_right (h i)]

theorem Strip.spare (hs : Strip f q) (hm : m.Good) :
    m.avg (fun i => Rate.spare (f i) (q i)) = Rate.spare (m.avg f) (m.avg q) := by
  unfold Rate.spare
  rcases hs.1 with h|h
  · simp only [max_eq_left (sub_nonpos.mpr (m.avg_mono hm h)),
      fun i => max_eq_left (sub_nonpos.mpr (h i)),W3.avg_const hm]
  simp only [max_eq_right (sub_nonneg.mpr (m.avg_mono hm h)),
    fun i => max_eq_right (sub_nonneg.mpr (h i)),W3.avg_sub]

theorem Strip.hinge (hs : Strip f q) (hm : m.Good) :
    m.avg (fun i => Rate.hinge (f i) (q i)) = Rate.hinge (m.avg f) (m.avg q) := by
  unfold Rate.hinge
  rcases hs.2 with h|h
  · have he := m.avg_mono hm (f:=fun i => 2*q i-1) h
    simp only [W3.avg_sub,W3.avg_mul,W3.avg_const hm] at he
    simp only [max_eq_left (sub_nonpos.mpr he),
      fun i => max_eq_left (sub_nonpos.mpr (h i)),W3.avg_const hm]
  have he := m.avg_mono hm (g:=fun i => 2*q i-1) h
  simp only [W3.avg_sub,W3.avg_mul,W3.avg_const hm] at he
  simp only [max_eq_right (sub_nonneg.mpr he),
    fun i => max_eq_right (sub_nonneg.mpr (h i)),W3.avg_sub,W3.avg_mul,W3.avg_const hm]

theorem cut_strip {k : Kind} {p : Patch} {lo : Bool} (hp : PatchOK k p lo) (j : Cut) :
    Strip (fun i => (p i).f) (fun i => j.atF (p i).f) := by
  have range (i) : 0 ≤ (p i).f ∧ (p i).f ≤ 1 :=
    ⟨(hp i).1.2.2.1,(hp i).1.2.2.2.1⟩
  cases j with
  | zero =>
    exact ⟨.inl fun i => (range i).1,
      .inl fun i => by simp only [Cut.atF]; linarith only [range i]⟩
  | half =>
    refine ⟨?_,.inl fun i => by simp only [Cut.atF]; linarith only [range i]⟩
    cases lo
    · exact .inl fun i => (hp i).2
    exact .inr fun i => (hp i).2
  | fraction =>
    exact ⟨.inl fun _ => le_rfl,
      .inl fun i => by simp only [Cut.atF]; linarith only [range i]⟩
  | middle =>
    exact ⟨.inr fun i => by simp only [Cut.atF]; linarith only [range i],
      .inl fun i => by simp only [Cut.atF]; linarith⟩
  | one =>
    exact ⟨.inr fun i => (range i).2,
      .inr fun i => by simp only [Cut.atF]; linarith only [range i]⟩

end R65.Rate
