import RP.SF167.SlopePlanes
import RP.SF167.EarlyPrices
namespace R67.Price
noncomputable section
variable {W : Box} {s f h u v grant : ℚ} {k : Kind} {j : State}
    {t : Base} {z : Action} {P : Plan} {E : Envelope} {q : Role}

theorem linear_last {s0 s1 f0 f1 x : ℚ} {real : Bool}
    (h₀ : lastPay s0 f0 v grant real P) (h₁ : lastPay s1 f1 v grant real P)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    lastPay (mix x s0 s1) (mix x f0 f1) v grant real P := by
  refine ⟨h₀.1,fun he => ?_,?_⟩
  · have hh := combine_bound hx hx' (h₀.2.1 he) (h₁.2.1 he)
    unfold H mix at *
    linarith only [hh]
  · have hh := combine_bound hx hx' h₀.2.2 h₁.2.2
    unfold B mix at *
    linarith only [hh]

theorem last_inside (hi : W.In s f) (hl : lastBox W j t z) {real : Bool}
    (hr : required W.kind real = true) :
    lastPay s f z.v (t.bonus j) real (z.arrange W.kind t j real) := by
  specialize hl real (by cases real <;> simp) hr
  have hh : ∀ q ∈ [W.f0,W.f1], lastPay s q z.v (t.bonus j) real (z.arrange W.kind t j real) := by
    intro q hq
    obtain ⟨x,hx,hx',he⟩ := within hi.1 hi.2.1
    have h := linear_last (hl q hq W.low (by simp)) (hl q hq W.high (by simp)) hx hx'
    rw [← he,show mix x q q = q by unfold mix;ring] at h
    exact h
  obtain ⟨x,hx,hx',he⟩ := within hi.2.2.1 hi.2.2.2
  have h := linear_last (hh W.f0 (by simp)) (hh W.f1 (by simp)) hx hx'
  rw [← he,show mix x s s = s by unfold mix;ring] at h
  exact h

theorem at_end {F : Four} {e : Bool} (hp : probes W f P F) (hs : F.fits f h u) :
    endpoint W.high f h u W.kind e P := by
  have hu (q t : ℚ) (hi : duo W f q P t) : due W.high f q W.kind e P ≤ t := by
    cases e with
    | true => exact hi.2
    | false => exact hi.1
  exact ⟨(hu _ _ hp.1).trans (by simpa [shareAt] using hs.1),
    (hu _ _ hp.2.1).trans hs.2.1,(hu _ _ hp.2.2.1).trans hs.2.2.1,
    (hu _ _ hp.2.2.2).trans (by simpa [shareAt] using hs.2.2.2)⟩

theorem weak (hi : W.In s f) (hv : 0 ≤ v) :
    weakH W t j v ≤ H s (t.bonus j) v ∧ weakB W t j v ≤ B s (t.bonus j) v := by
  have h := mul_le_mul_of_nonneg_right hi.2.1 hv
  unfold weakH weakB H B
  constructor <;> linarith only [h,hi.1]

theorem plan_mono (hp : Permits q P) (hs : s ≤ h) (f t : ℚ) (e : Bool) :
    due s f t k e P ≤ due h f t k e P := by
  obtain ⟨_,_,hx,_,hz,_,_,hy,_⟩ := hp.shape
  unfold due
  have hh := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hy)
  have h₁ := mul_le_mul_of_nonneg_right hs hx
  have h₂ := mul_le_mul_of_nonneg_right hs hz
  split <;> linarith only [hh,h₁,h₂]

structure Obligations (k : Kind) (s f h u : ℚ) : Prop where
  three : 2*a/3+d*(s-1) ≤ h ∧ 2*a/3+d*(s-2) ≤ u
  regular : ∀ D, Permits .ordinary D →
    ordinaryDue s f 1 D ≤ h ∧ ordinaryDue s f 2 D ≤ u
  critical : ∀ t, t ≠ .ordinary → ∀ D, Permits t D → ∀ l, 0 ≤ l → l ≤ 1 → ∀ z,
    due s f l k z D ≤ shareAt h u l

theorem pure_inside (ho : W.ordered) (hi : W.In s f) (hv : 0 ≤ v)
    (hd : dominated W E) (hb : pureBox W E t j v) :
    Obligations W.kind s f (H s (t.bonus j) v) (B s (t.bonus j) v) := by
  obtain ⟨h₁,h₂⟩ := weak (t:=t) (j:=j) hi hv
  obtain ⟨ha,hb,hc,he,hf,hg⟩ := hb
  constructor
  · have hh := mul_le_mul_of_nonneg_left hi.2.1 (show 0 ≤ d by norm_num [d,grid])
    constructor <;> linarith only [ha,hb,hh,h₁,h₂]
  · intro D hD
    have ht := (hd _ _ hD).2
    rw [ite_eq_left rfl] at ht
    have hs := mul_le_mul_of_nonneg_right hi.2.1 (hD.shape.2.2.1)
    have hq : 0 ≤ D.c := (hD.shape.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1
    have hl := mul_le_mul_of_nonneg_right hi.2.2.2 hq
    obtain ⟨ht₁,ht₂⟩ := ht
    unfold ordinaryDue at *
    constructor <;> linarith only [hc,he,hl,hs,ht₁,ht₂,h₁,h₂]
  · intro t' hne D hD l hl hu z
    have ht := (hd _ _ hD).2
    rw [ite_eq_right hne] at ht
    have h := between_corners ho.2.2.2.1 ho.2.2.2.2.2 hi.2.2.1 hi.2.2.2 hl hu
      (at_end (e:=z) ht.1 hf) (at_end ht.2 hg)
    exact (plan_mono hD hi.2.1 f l z).trans (h.trans (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left h₂ hl)))

end
end R67.Price
