module

public import OFT.Online
public import OFT.Offline
public import OFT.Margins
public import OFT.Menu

/-! A single finite construction combining online and offline estimates.
Even the release train, all scales and the unused list suffix are public. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

/-- Integer multiplication clearing all table gaps also clears
the release times. The train starts at an integer even in real time. -/
def Menu.Clears {ι : Type} (I : Menu ι) := ∀ n : ℕ, (∀ i, Integral (scale n (I.g i))) →
  ∀ i, NatTime (n*I.r i)

theorem Draw.force {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    {g : Gaps} (P : Draw g) (z : Gaps) {C H b a ξ : ℝ} {slot : Bool}
    (hc : 0 ≤ C) (hb : 1 < b) (ha : 0 < a) (haH : a ≤ H)
    (pg : Positive g) (pg' : Positive (g++z)) (eh : Entry g a)
    (hlo : ∀ x, Entry g x → a ≤ x ∧ x ≤ g.sum)
    (hr : P.Residual H ξ) (hξ : ξ ≤ g.sum)
    (gap : ∀ d : ℝ, (Fintype.card κ : ℝ)*a ≤ d →
      C*(baseCost (Fintype.card ι) (b*g.sum) + d*tailCost (Fintype.card ι) P.π (b*g.sum) a) <
        d*queueFloor (Fintype.card ι) P.π (g.sum-ξ) (b*H))
    (σ : ι ⊕ κ → ℝ) (hs : ∀ i, 1 ≤ σ i ∧ σ i ≤ b)
    (hi : slot = true → ∀ i, Integral (scale (σ i) (g++z))) :
    ∃ I : Menu (ι ⊕ κ), I.Valid slot ∧ (∀ i, I.g i = scale (σ i) (g++z)) ∧ I.Clears ∧ I.Hard slot C := by
  let l (i : ι) := σ (.inl i)
  have hp (i) := lt_of_lt_of_le zero_lt_one (hs i).1
  have hl (i : ι) : 0 < l i := hp _
  let s : Stream κ :=
    ⟨P.start l,fun j => σ (.inr j)*a,(P.start_nat l).nn,fun j => mul_pos (hp _) ha⟩
  let I : Menu (ι ⊕ κ) := ⟨s.r ι,fun i => scale (σ i) (g++z)⟩
  have ht : NatTime s.T := P.start_nat l
  have hq (h : slot = true) (j : κ) : NatTime (s.q j) :=
    (scale_entry (eh.append z)).integer (hi h (.inr j))
  have hv : I.Valid slot := by
    intro i
    refine ⟨?_,scale_pos (hp i) pg',?_,fun h => ⟨s.r_nat ht (hq h) i,hi h i⟩⟩
    · cases i with
      | inl => exact le_rfl
      | inr j => exact add_nonneg s.nn (prior_nn s.qn j)
    · intro he
      have h : Entry (I.g i) (σ i*a) := scale_entry (eh.append z)
      rw [he] at h
      obtain ⟨u,v,e,hu,_⟩ := h
      simp [hu] at e
  have hH : 0 < H := ha.trans_le haH
  have hbn : 0 < b := by linarith
  have hu : 0 < b*H := mul_pos hbn hH
  have hB : 0 ≤ g.sum := pg.sum_nonneg
  have hsL (i : ι) (w) : l i*P.X w ≤ b*g.sum :=
    mul_le_mul (hs _).2 (hlo _ (P.hits w)).2 ((P.hits w).pos pg).le hbn.le
  have hsa (i : ι) (w) : a ≤ l i*P.X w :=
    (hlo _ (P.hits w)).1.trans (le_mul_of_one_le_left ((P.hits w).pos pg).le (hs _).1)
  have hdu : (Fintype.card κ:ℝ)*a ≤ s.dur := by
    have he (j : κ) : a ≤ s.q j := le_mul_of_one_le_left ha.le (hs _).1
    simpa [Stream.dur] using sum_le_sum (s:=univ) (fun j _ => he j)
  let p (ω : ι → P.α) := s.p (P.old l ω)
  let B (ω : ι → P.α) := s.inject (P.plan pg hl ω).run
  have hmem (ω : ι → P.α) : I.Has (p ω) := by
    rintro (i|j)
    · exact scale_entry ((P.hits (ω i)).append z)
    · exact scale_entry (eh.append z)
  have hoff (ω : ι → P.α) : Legal slot I.r (p ω) (B ω) := by
    have he : Feasible I.r (p ω) (B ω) := by
      have he' := s.feasible (P.plan pg hl ω).feasible
      rw [P.plan_p pg hl] at he'
      exact he'
    refine ⟨he, fun h => he.slots (s.grid ?_ ht (hq h))⟩
    intro i t hti
    refine Batch.natural _ ?_ i hti
    intro j
    rw [P.plan_p pg hl]
    exact (hmem ω (.inl j)).integer (hi h _)
  have clock : I.Clears := by
    intro n hn
    have he (j : κ) : NatTime (n*s.q j) :=
      (scale_entry (scale_entry (eh.append z))).integer (hn (.inr j))
    rintro (i|j)
    · change NatTime ((n:ℝ)*0)
      simp
    · change NatTime ((n:ℝ)*(s.T + prior univ s.q j))
      rw [mul_add,prior,mul_sum]
      obtain ⟨r,hT'⟩ := ht
      rw [hT',←Nat.cast_mul]
      exact (NatTime.nat _).add (NatTime.sum (fun i _ => he i))
  refine ⟨I,hv,fun i => rfl,clock,I.from_law (P.law.iid ι) p B hmem hoff
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (P.avg_offline s pg hl ha hsa (mul_nonneg hbn.le hB) hsL le_rfl) hc) (gap s.dur hdu)) ?_⟩
  intro A hA hB'
  exact P.avg_online hr pg (fun i => (hs _).1)
    (fun i => mul_le_mul_of_nonneg_right (hs _).2 hH.le) hu hξ
    (fun j => mul_le_mul (hs _).2 haH ha.le hbn.le) rfl hA hB'

end OFT
