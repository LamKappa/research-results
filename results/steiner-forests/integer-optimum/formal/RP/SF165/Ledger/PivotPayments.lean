import RP.SF165.Ledger.Splits
import RP.SF167.RowsEarly

namespace R65.Rebate
open R67 R67.Era Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D} {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)


theorem bounds (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) (i : Mask D) :
    0 ≤ extra g P F h T s b i ∧ extra g P F h T s b i ≤ b.1.len := by
  obtain ⟨ha,hb⟩ := at_tilt g P F h T s b
  unfold extra
  split
  · exact ⟨(mul_pos ha b.1.pos).le,mul_le_of_le_one_left b.1.pos.le hb⟩
  · exact ⟨le_rfl,b.1.pos.le⟩

/- A receipt whose public signature was late at the maximum cutoff
is attached to a pivot, even if its source occurrence was very early.
The estimate is uniform and does not multiply by the number of grades. -/
include hc in
theorem on_pivots (J : Finset V) :
    ∃ R : Finset D,R.card ≤ Supply.Grades.mStar ∧
      ∀ b ∈ book g T,Direct g P F T J (word g b.2) →
        ∃ d ∈ R,word g b.2 d ≠ 0 := by
  obtain ⟨R,hR⟩ := Season.choose_pivot hc J (fun _ => Supply.Grades.mStar)
  exact ⟨R,hR.length, fun _ _ hd => hR.witness
    (show J ∈ owners g P F _ by rw [hd.1];exact mem_singleton_self _) hd.2.2⟩

theorem rooms (K : Finset D) (A : Finset (Occ V E)) (ha : A ⊆ book g T)
    (hr : ∀ b ∈ A,∃ d ∈ K,word g b.2 d ≠ 0)
    (ht : ∀ b ∈ A,0 < count g P F b.1 J) :
    ∑ b ∈ A,b.1.len ≤ 2*(K.card:ℚ)*age g P F T J := by
  have he : A = (book g T).filter (· ∈ A) := by
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨ha h,h⟩,fun h => (mem_filter.mp h).2⟩
  conv_lhs => rw [he,sum_filter,book,sum_sigma]
  rw [age,sum_filter,mul_sum]
  apply sum_le_sum
  intro r _
  let H := (g.active r.old).filter fun U => (⟨r,U⟩ : Occ V E) ∈ A
  have hh (U) (h : U ∈ H) : U ∈ g.active r.old ∧ ∃ d ∈ K,word g U d ≠ 0 :=
    ⟨(mem_filter.mp h).1,hr ⟨r,U⟩ (mem_filter.mp h).2⟩
  change (∑ U ∈ g.active r.old, if (⟨r,U⟩ : Occ V E) ∈ A then r.len else 0) ≤ _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  split
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Season.width_named g r K hh) r.pos.le
  next hn =>
    have h0 : H = ∅ := eq_empty_of_forall_notMem fun U hu =>
      hn (ht ⟨r,U⟩ (mem_filter.mp hu).2)
    change (H.card:ℚ) * r.len ≤ _
    rw [h0,card_empty,Nat.cast_zero,zero_mul,mul_zero]

include hc in
theorem direct_bound (J : Finset V) :
    (∑ b ∈ book g T with Direct g P F T J (word g b.2),b.1.len) ≤
      2*Supply.Grades.mStar*age g P F T J := by
  obtain ⟨R,hR,hw⟩ := on_pivots hc J
  have hn : 0 ≤ age g P F T J := sum_nonneg fun r _ => r.pos.le
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (R.card:ℚ) ≤ Supply.Grades.mStar by exact_mod_cast hR) (by norm_num : (0:ℚ)≤2)) hn
  refine le_trans (rooms R _ (filter_subset ..) ?_ ?_) ha
  · exact fun b hb => hw _ (mem_filter.mp hb).1 (mem_filter.mp hb).2
  · intro b hb
    obtain ⟨hx,hk⟩ := mem_filter.mp hb
    apply Season.active_at _ (at_book.mp hx).2
    rw [hk.1]
    exact mem_singleton_self _

end
end R65.Rebate
