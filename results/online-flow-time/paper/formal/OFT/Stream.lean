module

public import OFT.Split

/-! A deterministic train of later arrivals. The comparison schedule
immediately serves these arrivals, pausing the initial batch exactly once. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ] [LinearOrder κ]

def Run.OnGrid (A : Run ι) : Prop := ∀ i t, NatTime t → NatTime (A.y i t)

structure Stream (κ : Type) where
  T : ℝ
  q : κ → ℝ
  nn : 0 ≤ T
  pos : ∀ j, 0 < q j

namespace Stream
variable (s : Stream κ)

def dur := ∑ j, s.q j
omit [LinearOrder κ] in
theorem dn : 0 ≤ s.dur := sum_nonneg (fun j _ => (s.pos j).le)
omit [Fintype κ] [LinearOrder κ] in
theorem qn (j : κ) : 0 ≤ s.q j := (s.pos j).le

def r (ι : Type) : ι ⊕ κ → ℝ := Sum.elim (fun _ => 0) (fun j => s.T + prior univ s.q j)
def p (x : ι → ℝ) : ι ⊕ κ → ℝ := Sum.elim x s.q

def clock (t : ℝ) := t - piece s.T s.dur t
def resume (c : ℝ) := c + (if s.T < c then s.dur else 0)

omit [LinearOrder κ] in
theorem clock_mono : Monotone s.clock := by
  intro a b hab
  unfold clock
  linarith [piece.speed s.T s.dur hab]

omit [LinearOrder κ] in
theorem clock_hits (t c : ℝ) : c ≤ s.clock t ↔ s.resume c ≤ t := by
  unfold clock resume piece
  have hd := s.dn
  rw [min_def,max_def]
  split_ifs <;> constructor <;> intro h <;> linarith

omit [LinearOrder κ] in
theorem clock_nat (hT : NatTime s.T) (hq : ∀ j, NatTime (s.q j)) {t : ℝ}
    (ht : NatTime t) : NatTime (s.clock t) := by
  have hd : NatTime s.dur := NatTime.sum fun j _ => hq j
  exact ht.sub (piece.natural hT hd ht) ((min_le_left ..).trans
    (max_le (sub_le_self _ s.nn) ht.nn))

omit [Fintype ι] in
theorem r_nat (hT : NatTime s.T) (hq : ∀ j, NatTime (s.q j)) (i : ι ⊕ κ) :
    NatTime (s.r ι i) := by
  cases i with
  | inl => exact NatTime.zero
  | inr j => exact hT.add (prior_nat hq j)

def inject (A : Run ι) : Run (ι ⊕ κ) where
  y := Sum.elim (fun i t => A.y i (s.clock t))
    (fun j => piece (s.r ι (.inr j)) (s.q j))
  C := Sum.elim (fun i => s.resume (A.C i)) (fun j => s.r ι (.inr j) + s.q j)

theorem train (ι : Type) (t : ℝ) :
    ∑ j, piece (s.r ι (.inr j)) (s.q j) t = piece s.T s.dur t := by
  have h (j : κ) : piece (s.r ι (.inr j)) (s.q j) t =
      piece (prior univ s.q j) (s.q j) (t-s.T) := by
    simp [r,piece, sub_add_eq_sub_sub]
  simp only [h,serial_sum _ s.qn]
  simp [piece,dur]

theorem feasible {A : Run ι} {x : ι → ℝ} (ha : Feasible (fun _ => 0) x A) :
    Feasible (s.r ι) (s.p x) (s.inject A) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact le_rfl
    · exact add_nonneg s.nn (prior_nn s.qn j)
  · rintro (i|j)
    · exact ha.size i
    · exact s.pos j
  · rintro (i|j) t ht
    · exact ha.start i _ ((sub_le_self _ (piece.nn s.dn)).trans ht)
    · exact piece.start (s.qn j) ht
  · rintro (i|j)
    · exact (ha.mono i).comp s.clock_mono
    · exact piece.mono _ _
  · rintro (i|j) t
    · exact ha.upper i _
    · exact piece.le
  · intro a b hab
    simp only [Fintype.sum_sum_type,inject, Sum.elim_inl,Sum.elim_inr]
    have hh := ha.capacity _ _ (s.clock_mono hab)
    rw [sum_sub_distrib (f:=fun j => piece (s.r ι (.inr j)) (s.q j) b),
      s.train,s.train]
    unfold clock at *
    linarith
  · rintro (i|j) t
    · exact (ha.hits i (s.clock t)).trans (s.clock_hits t _)
    · exact piece.hits (s.pos j)

omit [Fintype ι] in
theorem grid {A : Run ι} (ha : A.OnGrid) (hT : NatTime s.T) (hq : ∀ j, NatTime (s.q j)) :
    (s.inject A).OnGrid := by
  rintro (i|j) t ht
  · exact ha i _ (s.clock_nat hT hq ht)
  · exact piece.natural (s.r_nat hT hq (.inr j)) (hq j) ht

theorem cost (A : Run ι) :
    (s.inject A).flow (s.r ι) =
      (∑ i, A.C i) + s.dur * ((∑ i, bit (s.T < A.C i)) + 1) := by
  have h (i : ι) : s.resume (A.C i) = A.C i + s.dur * bit (s.T < A.C i) := by
    unfold resume bit; split <;> simp_all
  simp only [Run.flow,Fintype.sum_sum_type,inject,Sum.elim_inl,Sum.elim_inr,
    h, show ∀ i, s.r ι (.inl i) = 0 from fun _ => rfl,sub_zero,add_sub_cancel_left,
    sum_add_distrib,← mul_sum]
  unfold dur
  ring

theorem offline [LinearOrder ι] (b : Batch ι) {a : ℝ} (ha : 0 < a) (hl : ∀ i, a ≤ b.p i) :
    (s.inject b.run).flow (s.r ι) ≤
      (Fintype.card ι : ℝ) * (∑ i, b.p i) +
      s.dur * ((∑ i, bit (0 < b.v i)) + 2 + max (b.Z-s.T) 0/a) := by
  rw [s.cost]
  apply add_le_add
  · simpa using sum_le_sum (s:=univ) (fun i _ => b.end_le i)
  · exact mul_le_mul_of_nonneg_left (by linarith [b.delayed ha hl s.T]) s.dn

/-- The fixed release train contributes at least t - T work by time t.
Writing workload as initial work minus *all* service plus arrivals allows
arbitrary time sharing, including idle policies. -/
theorem backlog {A : Run (ι ⊕ κ)} {x : ι → ℝ} (ha : Feasible (s.r ι) (s.p x) A)
    {t H : ℝ} (ht : s.T ≤ t) (hu : t ≤ s.T+s.dur) (hH : 0 ≤ H) (hq : ∀ j, s.q j ≤ H) :
    (∑ i, x i) - s.T ≤ (∑ i, (x i - A.y (.inl i) t)) +
      H * ∑ j, bit (s.r ι (.inr j) ≤ t ∧ t < A.C (.inr j)) := by
  have hh (j : κ) : piece (s.r ι (.inr j)) (s.q j) t - A.y (.inr j) t ≤
      H * bit (s.r ι (.inr j) ≤ t ∧ t < A.C (.inr j)) := by
    by_cases h : s.r ι (.inr j) ≤ t
    · by_cases e : t < A.C (.inr j)
      · rw [bit_yes (And.intro h e),mul_one]
        exact (sub_le_self _ (ha.nn _ _)).trans (piece.le.trans (hq j))
      · rw [(ha.hits _ _).mpr (le_of_not_gt e)]
        exact (sub_nonpos.mpr piece.le).trans (mul_nonneg hH (bit_nonneg _))
    · rw [piece.start (s.qn j) (le_of_not_ge h),ha.start _ _ (le_of_not_ge h),sub_self]
      exact mul_nonneg hH (bit_nonneg _)
  have Hh := sum_le_sum (s:=univ) fun j _ => hh j
  rw [sum_sub_distrib,s.train,piece,max_eq_left (sub_nonneg.mpr ht),
    min_eq_left (by linarith : t-s.T ≤ s.dur),← mul_sum] at Hh
  have Hc := ha.cap_zero t (s.nn.trans ht)
  rw [Fintype.sum_sum_type] at Hc
  rw [sum_sub_distrib]
  linarith

theorem jobs (A : Run (ι ⊕ κ)) {t : ℝ} (ht : s.T ≤ t) :
    A.queue (s.r ι) t = (∑ i, bit (t < A.C (.inl i))) +
      ∑ j, bit (s.r ι (.inr j) ≤ t ∧ t < A.C (.inr j)) := by
  rw [Run.queue_count,Fintype.sum_sum_type]
  simp [bit,r,s.nn.trans ht]
  refine sum_congr rfl (fun j _ => ?_)
  congr 1

end Stream
end OFT
