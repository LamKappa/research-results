import Param.Policy

/-! In a simultaneous FF group, every bin other than the newest
contains at least r items through the dispatch cut. Among those bins
at most one can have load below r/(r+1). -/
noncomputable section
namespace OBP.Param
open FF

def Limited (r : ℕ) (b : Marked) := ∀ x ∈ b.bin, x.s ≤ 1/(r:ℝ)
def Heavy (r : ℕ) (b : Marked) := (r:ℝ) ≤ (r+1:ℝ)*vol b.bin

variable {r : ℕ} {x y z : Marked} {t : ℝ}

/-- Here x is newest, y refused its mark and z precedes y.
All lower estimates on y use actual items through t. -/
theorem heavy_or (hr : 0 < r) (hx : Limited r x) (hy : Limited r y)
    (hxy : Rejected x.bin y.bin) (hyz : Rejected y.bin z.bin)
    (hx' : x.w.a ≤ t) (hy' : t ≤ y.w.d) (hz' : t ≤ z.w.d) :
    Heavy r y ∨ Heavy r z := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hq : 0 < (r:ℝ)+1 := by positivity
  let s := through y.bin t
  have high : 1 < vol s + x.w.s := rejection (x:=x) (y:=y) hxy hx' hy'
  have ub : vol s ≤ (s.card:ℝ) / r := by
    have h := Multiset.sum_le_card_nsmul (s.map Item.s) (1/(r:ℝ)) (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      exact hy b (Multiset.mem_filter.mp hb).1)
    rw [Multiset.card_map,nsmul_eq_mul,← mul_div_assoc,mul_one] at h
    exact h
  have card : (r:ℝ) ≤ s.card := by
    have hh : (1:ℝ) < ((s.card:ℝ)+1) / r := by
      rw [add_div]; linarith [hx x.w x.mem]
    have : r < s.card + 1 := by
      exact_mod_cast (show (r:ℝ) < s.card + 1 by linarith [(lt_div_iff₀ hp).mp hh])
    exact_mod_cast (show r ≤ s.card by omega)
  by_cases hz : Heavy r z
  · exact .inr hz
  left
  have low : (s.card:ℝ) / ((r:ℝ)+1) ≤ vol s := by
    have h : ∀ a ∈ s.map Item.s, 1 / ((r:ℝ)+1) ≤ a := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨hb',ht⟩ := Multiset.mem_filter.mp hb
      have hrej := hyz b hb' t ht (fun w hw => hz'.trans (z.early w hw))
      have hsz : vol z.bin + b.s > 1 := by linarith [z.trunc t]
      unfold Heavy at hz
      rw [div_le_iff₀ hq]
      linarith [mul_lt_mul_of_pos_left hsz hq]
    have hs := Multiset.card_nsmul_le_sum h
    rw [Multiset.card_map,nsmul_eq_mul,← mul_div_assoc,mul_one] at hs
    exact hs
  unfold Heavy
  have ht : vol s ≤ vol y.bin := y.trunc t
  linarith [(div_le_iff₀ hq).mp low,mul_le_mul_of_nonneg_left ht hq.le]

theorem heavy_sum (l : List Marked) (h : ∀ b ∈ l, Heavy r b) :
    (l.length:ℝ)*r ≤ (r+1:ℝ)*weight l := by
  induction l with
  | nil => simp [weight]
  | cons b l ih =>
    obtain ⟨hb,ht⟩ := List.forall_mem_cons.mp h
    unfold Heavy at hb
    rw [List.length_cons,Nat.cast_succ,weight]
    linarith [ih ht]

private theorem mark_mem (a : Marked) (xs : List Marked) (ha : a ∈ xs) : a.w ∈ marks xs := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [marks]
    exact Multiset.mem_cons_of_mem (ih ha)

theorem size_bound (hr : 0 < r) (x : Marked) (l : List Marked) (hne : l ≠ [])
    (ho : Ordered (x::l)) (hc : Covers (marks (x::l)) t)
    (hl : ∀ b ∈ x::l, Limited r b) :
    (l.length:ℝ)*r + 1 ≤ (r+1:ℝ)*weight (x::l) := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨hx,hrest⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hy,hls⟩ := List.forall_mem_cons.mp hrest
    obtain ⟨xt,ht⟩ := common_cons.mp hc
    obtain ⟨yt,hlt⟩ := common_cons.mp ht
    obtain ⟨xr,ord⟩ := List.pairwise_cons.mp ho
    have rxy := xr y (by simp)
    have hq : 0 < (r:ℝ)+1 := by positivity
    have pairVol : 1 < vol x.bin + vol y.bin := by
      linarith [pair (x:=x) (y:=y) rxy xt.1 yt.2, x.bound]
    rw [List.length_cons,Nat.cast_succ,weight,weight]
    by_cases both : Heavy r y ∧ l ≠ []
    · have recB := ih both.2
        (List.pairwise_cons.mpr ⟨fun z hz => xr z (by simp [hz]),(List.pairwise_cons.mp ord).2⟩)
        (common_cons.mpr ⟨xt,hlt⟩) (List.forall_mem_cons.mpr ⟨hx,hls⟩)
      have hyb := both.1
      unfold Heavy at hyb
      rw [weight] at recB
      linarith
    have hall : ∀ z ∈ l, Heavy r z := by
      intro z hz
      have hz' : t ≤ z.w.d := (hlt z.w (mark_mem z l hz)).2
      exact (heavy_or (x:=x) (y:=y) (z:=z) hr hx hy rxy
        ((List.pairwise_cons.mp ord).1 z hz) xt.1 yt.2 hz').resolve_left
          (fun hh => both ⟨hh,List.ne_nil_of_mem hz⟩)
    linarith [heavy_sum l hall,mul_lt_mul_of_pos_left pairVol hq]

/-- With k older bins the two estimates meet at k = r+1. -/
theorem envelope {k a S w : ℝ} (ha : 3 ≤ a) (hk : 1 ≤ k)
    (sz : k*a+1 ≤ (a+1)*S) (ch : k ≤ S-w+1) (st : k ≤ S-w+k*w) :
    (a^2+a+1)*k ≤ (a+1)^2*S := by
  rcases le_total k (a+1) with h|h
  · linarith only [h,mul_le_mul_of_nonneg_left sz (show 0 ≤ a+1 by linarith)]
  have g : k^2-k+1 ≤ k*S := by
    linarith only [st, mul_le_mul_of_nonneg_left ch (show 0 ≤ k-1 by linarith)]
  have ha' : 0 ≤ a*k-(a+1) := by nlinarith
  have diff := mul_nonneg (sub_nonneg.mpr h) ha'
  apply le_of_mul_le_mul_left _ (show 0 < k by linarith)
  linarith only [diff,mul_le_mul_of_nonneg_left g (sq_nonneg (a+1))]

end OBP.Param
