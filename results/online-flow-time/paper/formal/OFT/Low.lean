module

public import OFT.High

/-! Between high-class intervals the old-low and missed sets only
shrink. Any increase in the late service gap is service to the unique
old low job, bounded by its prefix allowance. -/
@[expose] public section

noncomputable section
namespace OFT.Instance.Shift
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {I : Instance ι} {s v : State ι} {w : Pile ι}
  {B : Run ι} {h l : ι → ℤ} {k lo : ℤ} {β : ℕ} {Λ : ℝ} {i j y : ι}
  (e : I.Shift s y v w)

include e

theorem gap_rise (b : Feasible I.r I.p B) (l : ι → ℤ) (k : ℤ) :
    delta B v l k ≤ delta B s l k + ((v.t-s.t) - ∑ i ∈ late l k, inc (some y) (v.t-s.t) i) := by
  have hh (i : ι) : B.y i v.t - v.x i = (B.y i s.t - s.x i) +
      ((B.y i v.t - B.y i s.t) - inc (some y) (v.t-s.t) i) := by rw [e.service];ring
  unfold delta
  simp only [hh]
  rw [sum_add_distrib,sum_sub_distrib (f:=fun i => B.y i v.t - B.y i s.t)]
  exact add_le_add le_rfl (sub_le_sub (b.cap e.dt _) le_rfl)

theorem no_rise (b : Feasible I.r I.p B) (he : l y < k) :
    delta B v l k ≤ delta B s l k := by
  have hh := e.gap_rise b l k
  have heq : ∑ i ∈ late l k, inc (some y) (v.t-s.t) i = v.t-s.t := by
    rw [sum_eq_single y,inc_same]
    · intro j _ hj; exact inc_miss (by simp [Ne.symm hj]) _
    · exact fun h => False.elim (h (mem_late.mpr he))
  simpa [heq] using hh

theorem bounded_rise (b : Feasible I.r I.p B)
    (h : delta B s l k ≤ s.x y) : delta B v l k ≤ v.x y := by
  have hh := e.gap_rise b l k
  have hn : 0 ≤ ∑ i ∈ late l k, inc (some y) (v.t-s.t) i :=
    sum_nonneg fun i _ => inc_nn _ _ (sub_nonneg.mpr e.dt)
  rw [e.service,inc_same]
  linarith

omit e in
theorem age (hc : (I.stack s).c y < k) :
    delta B v (I.bump s l y) k = delta B v l k := by rw [delta,bump_late hc];rfl

theorem low_old (a : Account I B β Λ lo s (I.stack s) h l)
    (hl : lo < k) (hc : (I.stack s).c y < k)
    (hi : OldLow w (I.bump s l y) k i) : OldLow (I.stack s) l k i :=
  ⟨le_of_not_gt (fun hn => hi.1.not_gt ((bump_small hc i).mpr hn)),e.old_low a hl hi⟩

theorem low_miss (a : Account I B β Λ lo s (I.stack s) h l)
    (hl : lo < k) (hc : (I.stack s).c y < k) :
    missed w (I.mark s lo h y) (I.bump s l y) k ⊆ missed (I.stack s) h l k := by
  intro i hi
  apply mem_missed.mpr
  rcases mem_missed.mp hi with hh|⟨he,hq,hh⟩
  · exact Or.inl (e.low_old a hl hc hh)
  have ho : k ≤ l i := le_of_not_gt (fun hn => he.not_gt ((bump_small hc i).mpr hn))
  by_cases hw : i ∈ ((I.stack s).press y).Q
  · have hi' := (Pile.mem_press_Q.mp hw).2
    rw [mark_wait hw] at hh
    exact Or.inr ⟨ho,hi',(le_min (a.regular.height _ hi') (le_max_left ..)).trans_lt hh⟩
  · have hr := from_old a hl he
    obtain rfl := (e.newQ i hq hw).resolve_right (not_lt.mpr hr)
    exact Or.inl ⟨ho,by rw [stack_active];exact e.chosen,hc⟩

theorem paid {M : ℝ} (hn : 0 ≤ M) (hw : ∀ i, Allowance (I.g i) M)
    (hc : (I.stack s).c y < k) : v.x y ≤ M * dy k := by
  have hf := e.ok.fit e.chosen
  exact e.endpt.trans ((hw y _ hf.exposed (Cursor.seen_ne _)).trans
    (mul_le_mul_of_nonneg_left (dy_mono (Int.add_one_le_of_lt hc)) hn))

theorem low (b : Feasible I.r I.p B) (hn : 0 ≤ Λ) (hw : ∀ i, Allowance (I.g i) Λ)
    (a : Account I B β Λ lo s (I.stack s) h l)
    (hl : lo < k) (hc : (I.stack s).c y < k) :
    Safe B v w (I.mark s lo h y) (I.bump s l y) Λ k := by
  have old := a.safe k hl
  have he := e.low_miss a hl hc
  have hq (hy : k ≤ l y) : OldLow (I.stack s) l k y :=
    ⟨hy,by rw [stack_active];exact e.chosen,hc⟩
  have ho := fun i (hi : OldLow w (I.bump s l y) k i) => e.low_old a hl hc hi
  have hd : delta B v (I.bump s l y) k = delta B v l k := age hc
  refine ⟨?_,fun i j hi hj => old.unique i j (ho _ hi) (ho _ hj),?_,
    (card_le_card he).trans old.two,?_⟩
  · rw [hd]
    rcases lt_or_ge (l y) k with hy|hy
    · exact (e.no_rise b hy).trans old.cost
    · exact (e.bounded_rise b (old.save _ (hq hy))).trans (e.paid hn hw hc)
  · intro i hi
    rw [hd]
    rcases lt_or_ge (l y) k with hy|hy
    · exact (e.no_rise b hy).trans ((old.save _ (ho _ hi)).trans
        ((le_add_of_nonneg_right (inc_nn (some y) i (sub_nonneg.mpr e.dt))).trans_eq (e.service i).symm))
    · have eq := old.unique y i (hq hy) (ho i hi)
      rw [eq]
      exact e.bounded_rise b (old.save _ (hq hy))
  · intro j _ hj
    obtain ⟨hj',hh⟩ := mark_old hl hj
    have hjq := (Pile.mem_press_Q.mp hj').2
    have ht : h j = k := by
      unfold Pile.boost at hh
      have h' := a.regular.height j hjq
      omega
    obtain ⟨hz,hn',he'⟩ := old.sharp j hjq ht
    have hy : l y < k := lt_of_not_ge fun hy => hn' y (hq hy)
    exact ⟨hd.le.trans ((e.no_rise b hy).trans hz),
      fun i hi => hn' i (ho _ hi),(card_le_card he).trans he'⟩

end OFT.Instance.Shift
