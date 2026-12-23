module

public import OFT.Base

/-! Joint list-size/span witnesses. All table entries, including the first
gap from zero, contribute to the count. Integer witnesses are built natively
by rounding *below* an arbitrary real cap. -/

@[expose] public section

namespace OFT

def Integral (g : Gaps) : Prop := ∀ x ∈ g, ∃ k : ℕ, x = k

theorem Integral.sum {g : Gaps} (hg : Integral g) : ∃ k : ℕ, g.sum = k := by
  induction g with
  | nil => exact ⟨0, by simp⟩
  | cons a g ih =>
    obtain ⟨i,hi⟩ := hg a (by simp)
    obtain ⟨j,hj⟩ := ih fun b hb => hg b (List.mem_cons_of_mem _ hb)
    exact ⟨i+j, by rw [List.sum_cons, hi, hj, Nat.cast_add]⟩

/-- Formula (10) on a prefix with a nonempty part before its final gap. -/
noncomputable def lastRatio (u : Gaps) (d : ℝ) : ℝ :=
  (u.sum + min d (MaxGap u)) / MaxGap u

lemma rep_pos (n : ℕ) {d : ℝ} (h : 0 < d) : Positive (List.replicate n d) := by
  intro x hx
  rwa [(List.mem_replicate.mp hx).2]

/-- A table with n+2 candidates; first gap a, then n+1 gaps d.
The last candidate is exactly a + (n+1)d. -/
theorem equallySpaced (n : ℕ) {μ a d : ℝ} (hd : 0 < d) (hda : d ≤ a)
    (hs : a + (n+1:ℝ)*d ≤ μ*a) :
    ∃ t : Table (n+2) μ, ∃ u : Gaps, t.gaps = u ++ [d] ∧
      t.first = a ∧ t.gaps.length = n+2 ∧ t.gaps.sum = a + (n+1:ℝ)*d ∧
      MaxGap u = a ∧ lastRatio u d = (a + (n+1:ℝ)*d) / a ∧
      (∀ z ∈ t.gaps, z = a ∨ z = d) := by
  have ha := hd.trans_le hda
  let u := a :: List.replicate n d
  have hu : MaxGap u = a := by
    refine max_eq_left (maxGap_le ha.le ?_)
    intro x h
    rwa [(List.mem_replicate.mp h).2]
  have he : u.sum = a + n*d := by simp [u, List.sum_replicate, nsmul_eq_mul]
  have endpt : (u ++ [d]).sum = a + (n+1:ℝ)*d := by
    simp [he]; ring
  let t : Table (n+2) μ := ⟨a, List.replicate n d ++ [d], by
      apply Positive.cons_iff.mpr
      refine ⟨ha,fun x hx => ?_⟩
      rcases List.mem_append.mp hx with h|h
      · rwa [(List.mem_replicate.mp h).2]
      · simp only [List.mem_singleton] at h; rwa [h],
    by simp [Nat.add_assoc], endpt.le.trans hs⟩
  refine ⟨t,u,rfl,rfl,?_,endpt,hu,?_,?_⟩
  · simp [Table.gaps,t,Nat.add_assoc]
  · rw [lastRatio,hu,he,min_eq_left hda]
    ring
  · intro z hz
    simp [Table.gaps,t,List.mem_replicate] at hz
    rcases hz with h|h|h
    · exact Or.inl h
    · exact Or.inr h.2
    · exact Or.inr h

/-- Entire real list with exactly m entries, exact span μ and final
lower-bound parameter equal to min(m, μ). -/
theorem fullSpan {m : ℕ} (hm : 2 ≤ m) {μ : ℝ} (hμ : 1 < μ) :
    ∃ t : Table m μ, ∃ (u : Gaps) (d : ℝ), t.gaps = u ++ [d] ∧
      t.gaps.length = m ∧ t.first = 1 ∧ t.gaps.sum = μ ∧
      0 < MaxGap u ∧ lastRatio u d = min (m:ℝ) μ := by
  obtain ⟨n,hn⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  subst m
  push_cast
  rcases le_total μ (n+2:ℝ) with h | h
  · let d := (μ-1)/(n+1:ℝ)
    have hn : 0 < (n+1:ℝ) := by positivity
    have hd : 0 < d := div_pos (by linarith) hn
    have hd1 : d ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
    have he : 1 + (n+1:ℝ)*d = μ := by unfold d; field_simp; ring
    obtain ⟨t,u,hg,hf,hl,hs,hu,hv,_⟩ := equallySpaced n hd hd1 (μ:=μ) (by linarith)
    exact ⟨t,u,d,hg,hl,hf,hs.trans he, by rw [hu]; norm_num,
       by rw [hv,he,div_one,min_eq_right h]⟩
  · let d := μ-(n+1:ℝ)
    have hd : 1 ≤ d := by unfold d; linarith
    let u := (1:ℝ)::List.replicate n (1:ℝ)
    have hu : MaxGap u = 1 := by
      refine max_eq_left (maxGap_le (by norm_num) ?_)
      intro x hx
      exact (List.mem_replicate.mp hx).2.le
    have he : u.sum = (n:ℝ)+1 := by simp [u,List.sum_replicate,nsmul_eq_mul,add_comm]
    have hb : (u ++ [d]).sum = μ := by simp [he,d]
    let t : Table (n+2) μ := ⟨1, List.replicate n 1 ++ [d], by
       intro z hz; simp [List.mem_replicate] at hz
       rcases hz with h|h|h
       · rw [h];norm_num
       · rw [h.2];norm_num
       · rw [h]; linarith,
       by simp [Nat.add_assoc], hb.le.trans (by simp)⟩
    exact ⟨t,u,d,rfl,by simp [t,Table.gaps,Nat.add_assoc],rfl,hb,by rw [hu];norm_num,
      by rw [lastRatio,hu,he,min_eq_right hd,div_one,min_eq_left h]; ring⟩

/-- No rationality assumption on μ. For each proposed ratio C below the
joint lower bound, an integer table with its final (10) value above C. -/
theorem integerWitness {m : ℕ} (hm : 2 ≤ m) {μ C : ℝ} (hμ : 1 < μ)
    (hc : C < min (m:ℝ) μ) :
    ∃ t : Table m μ, ∃ (u : Gaps) (d : ℝ), t.gaps = u ++ [d] ∧
      t.gaps.length = m ∧ Integral t.gaps ∧
      0 < MaxGap u ∧ C < lastRatio u d := by
  obtain ⟨n,hn⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  subst m
  push_cast at hc
  let s := min (n+2:ℝ) μ
  have hs1 : 1 < s := lt_min (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) hμ
  have hn : 0 < (n+1:ℝ) := by positivity
  have hs : 0 < s-max C 1 := sub_pos.mpr (max_lt hc hs1)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(s-max C 1))
  have hk1 : 1 < (k:ℝ)*(s-max C 1) := (div_lt_iff₀ hs).mp hk
  have kp : 0 < (k:ℝ) := (by positivity : 0 < 1/(s-max C 1)).trans hk
  let d := ⌊(s-1)*(k:ℝ)⌋₊
  have hi : (d:ℝ) ≤ (s-1)*k := Nat.floor_le (by exact mul_nonneg (by linarith) kp.le)
  have hj : (s-1)*(k:ℝ) < d+1 := Nat.lt_floor_add_one _
  have hp : (max C 1-1)*(k:ℝ) < d := by linarith
  have hd : 0 < (d:ℝ) := lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) kp.le) hp
  have ha : (d:ℝ) ≤ ((n+1)*k:ℕ) := by
    push_cast
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [show s ≤ (n+2:ℝ) from min_le_left _ _]) kp.le)
  have hb : (((n+1)*k:ℕ):ℝ) + (n+1:ℝ)*d ≤ μ*((n+1)*k:ℕ) := by
    push_cast
    have hh := hi.trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (show s ≤ μ from min_le_right _ _) 1) kp.le)
    linarith [mul_le_mul_of_nonneg_left hh hn.le]
  obtain ⟨t,u,hg,hf,hl,he,hu,hv,hw⟩ := equallySpaced n hd ha hb
  have hz : 0 < (((n+1)*k:ℕ):ℝ) := by push_cast; positivity
  refine ⟨t,u,_,hg,hl,?_,hu.symm ▸ hz,?_⟩
  · intro z h
    rcases hw z h with hz|hz
    · exact ⟨_,hz⟩
    · exact ⟨_,hz⟩
  · rw [hv, lt_div_iff₀ hz]
    have hx := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (le_max_left C (1:ℝ)) 1) kp.le) hp
    push_cast
    linarith [mul_lt_mul_of_pos_left hx hn]

end OFT
