import OBP.Clock

namespace OBP

private theorem fromEmpty {x : Item} {cs : List Bin} (h : Step x [] cs) :
    cs = [{x}] := by
  generalize he : ([] : List Bin) = bs at h
  cases h with
  | fresh => rw [← he]
  | reuse => simp at he

/-- Each point arrival is strictly later than all preceding dispatch
witnesses. It creates one new bin and its own dispatch witness. -/
theorem Gap.points {A : Online} {xs : List Item} {l u q : ℝ}
    (g : Gap A xs l u) (hq : 0 < q) (hu : q ≤ 1) (R : ℕ) :
    ∃ (ys : List Item) (p : Bin),
      Valid ys ∧ (ys : Bin) = (xs : Bin) + p ∧ cost A ys = cost A xs + R ∧
      p.card = R ∧ ∀ x ∈ p, l ≤ x.a ∧ x.a ≤ u ∧ x.a = x.d ∧ x.s = q := by
  induction R generalizing xs l with
  | zero => exact ⟨xs, 0, g.valid, by simp⟩
  | succ R ih =>
    let t := (l+u)/2
    have hlt : l < t := by dsimp [t]; linarith [g.lt]
    have htu : t < u := by dsimp [t]; linarith [g.lt]
    let x : Item := ⟨t, t, q⟩
    have hv : Valid (x :: xs) :=
      ⟨g.valid, fun y hy => (g.past y hy).trans hlt.le,
        le_rfl, hq, hu⟩
    obtain ⟨cs, he, hstep⟩ := g.extend (bs := []) (x := x) hlt (A.step x xs hv)
    rw [fromEmpty hstep, List.singleton_append] at he
    have g' : Gap A (x :: xs) t u := by
      refine ⟨hv, g.nonneg.trans hlt.le, htu, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        exact (g.past y hy).trans hlt.le
      · rw [he]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨x, by simp, le_rfl⟩
        obtain ⟨y, hy, hd⟩ := g.dead b hb
        exact ⟨y, hy, hd.trans hlt.le⟩
    obtain ⟨ys, p, hys, hp, hc, hcard, hw⟩ := ih g'
    refine ⟨ys, x ::ₘ p, hys, ?_, ?_, by simp [hcard], ?_⟩
    · rw [hp, Multiset.add_cons]
      exact Multiset.cons_add x (xs : Bin) p
    · rw [hc]
      simp only [cost, he, List.length_cons]
      omega
    · intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact ⟨hlt.le, htu.le, rfl, rfl⟩
      exact ⟨hlt.le.trans (hw y hy).1, (hw y hy).2⟩

end OBP
