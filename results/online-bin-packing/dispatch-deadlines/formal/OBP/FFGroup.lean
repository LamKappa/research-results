import OBP.Model

/-!
First-Fit charging. Bins are in reverse opening order. Keep one earliest-deadline
item as a mark for each bin. The marks remain a multiset throughout, including
when two distinct items have the same three coordinates.
-/

noncomputable section
namespace OBP.FF

def through (b : Bin) (t : ℝ) : Bin := b.filter (fun x => x.a ≤ t)

/-- An item in a newer bin was rejected by the older bin. This formulation
keeps the rejection valid at every later cut before the older bin leaves. -/
def Rejected (newer older : Bin) : Prop :=
  ∀ x ∈ newer, ∀ t, x.a ≤ t → (∀ y ∈ older, t ≤ y.d) → 1 < vol (through older t) + x.s

def Positive (b : Bin) : Prop := ∀ x ∈ b, 0 < x.s

theorem positive_sub {s b : Bin} (h : Positive b) (hs : s ≤ b) : Positive s :=
  fun x hx => h x (Multiset.mem_of_le hs hx)

theorem volume_nonneg {b : Bin} (h : Positive b) : 0 ≤ vol b := by
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  exact (h x hx).le

theorem volume_le {s b : Bin} (h : Positive b) (hs : s ≤ b) : vol s ≤ vol b := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hs
  rw [vol_add]
  exact le_add_of_nonneg_right (volume_nonneg (positive_sub h (Multiset.le_add_left u s)))

theorem item_le {x : Item} {b : Bin} (h : Positive b) (hx : x ∈ b) : x.s ≤ vol b := by
  simpa only [vol_singleton] using volume_le h (Multiset.singleton_le.mpr hx)

structure Marked where
  bin : Bin
  w : Item
  mem : w ∈ bin
  early : ∀ y ∈ bin, w.d ≤ y.d
  pos : Positive bin

def marks : List Marked → Bin
  | [] => 0
  | x :: l => x.w ::ₘ marks l

def weight : List Marked → ℝ
  | [] => 0
  | x :: l => vol x.bin + weight l

abbrev Ordered (l : List Marked) : Prop :=
  l.Pairwise (fun x y => Rejected x.bin y.bin)

theorem Marked.bound (x : Marked) : x.w.s ≤ vol x.bin := item_le x.pos x.mem

theorem Marked.trunc (x : Marked) (t : ℝ) : vol (through x.bin t) ≤ vol x.bin :=
  volume_le x.pos (Multiset.filter_le _ _)

theorem common_cons {x : Marked} {l : List Marked} {t : ℝ} :
    Covers (marks (x :: l)) t ↔ (x.w.a ≤ t ∧ t ≤ x.w.d) ∧ Covers (marks l) t := by
  simp [Covers, marks]

theorem rejection {x y : Marked} (h : Rejected x.bin y.bin) {t : ℝ}
    (ha : x.w.a ≤ t) (hd : t ≤ y.w.d) : 1 < vol (through y.bin t) + x.w.s :=
  h x.w x.mem t ha (fun z hz => hd.trans (y.early z hz))

theorem pair {x y : Marked} (h : Rejected x.bin y.bin) {t : ℝ}
    (ha : x.w.a ≤ t) (hd : t ≤ y.w.d) : 1 < vol y.bin + x.w.s :=
  (rejection h ha hd).trans_le (add_le_add_left (y.trunc t) _)

/-- Sum rejections of successive marks, paying each mark at most once. -/
theorem chain (x : Marked) (l : List Marked) (h : Ordered (x :: l))
    {t : ℝ} (hc : Covers (marks (x :: l)) t) :
    (l.length : ℝ) ≤ weight l + vol (marks (x :: l)) := by
  induction l generalizing x with
  | nil =>
    have hp := x.pos x.w x.mem
    simp [weight, marks, hp.le]
  | cons y ys ih =>
    obtain ⟨hx, hr⟩ := List.pairwise_cons.mp h
    obtain ⟨ht, hrest⟩ := common_cons.mp hc
    have hpair := pair (x := x) (y := y) (hx y (by simp)) ht.1 (common_cons.mp hrest).1.2
    have hi := ih y hr hrest
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, weight, marks, vol_cons]
    linarith

/-- Every older bin also rejected the newest mark. -/
theorem star (x : Marked) (l : List Marked) (h : Ordered (x :: l))
    {t : ℝ} (hc : Covers (marks (x :: l)) t) :
    (l.length : ℝ) ≤ weight l + l.length * x.w.s := by
  induction l with
  | nil => simp [weight]
  | cons y ys ih =>
    obtain ⟨hx, hr⟩ := List.pairwise_cons.mp h
    obtain ⟨ht, hrest⟩ := common_cons.mp hc
    obtain ⟨hy, hs⟩ := common_cons.mp hrest
    have hpair := pair (x := x) (y := y) (hx y (by simp)) ht.1 hy.2
    have hi := ih (List.pairwise_cons.mpr
      ⟨fun z hz => hx z (List.mem_cons_of_mem y hz), (List.pairwise_cons.mp hr).2⟩)
      (common_cons.mpr ⟨ht, hs⟩)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, weight, add_mul, one_mul]
    linarith

/-- With k older bins, the two rejection sums give k S ≥ k + (k-1)^2.
For k ≥ 3 this dominates the required (7/9) k^2. -/
theorem many_arith {k S w : ℝ} (hk : 3 ≤ k) (hc : k ≤ S - w + 1)
    (hs : k ≤ S - w + k * w) : 7 * k ≤ 9 * S := by
  by_contra! hn
  have a := mul_nonneg (show 0 ≤ k - 1 by linarith) (sub_nonneg.mpr hc)
  have b := mul_nonneg (show 0 ≤ k - 3 by linarith) (show 0 ≤ 2*k - 3 by linarith)
  have c := mul_pos (show 0 < k by linarith) (sub_pos.mpr hn)
  linarith only [a, b, c, hs]

theorem many (x : Marked) (l : List Marked) (h : Ordered (x :: l))
    {t : ℝ} (hc : Covers (marks (x :: l)) t) (hv : vol (marks (x :: l)) ≤ 1)
    (hk : 3 ≤ l.length) : 7 * (l.length : ℝ) ≤ 9 * weight (x :: l) := by
  apply many_arith (w := x.w.s) (by exact_mod_cast hk)
  · have h₁ := chain x l h hc
    rw [weight]
    linarith [x.bound]
  · have h₂ := star x l h hc
    rw [weight]
    linarith [x.bound]

/-- For three bins, low total load would leave only the mark in the
middle bin at the common time, contradicting the newest mark's rejection. -/
theorem triple (x y z : Marked) (h : Ordered [x,y,z])
    {t : ℝ} (hc : Covers (marks [x,y,z]) t) (hv : vol (marks [x,y,z]) ≤ 1) :
    5 < 3 * weight [x,y,z] := by
  obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp h
  have hy := (List.pairwise_cons.mp hrest).1
  obtain ⟨xt, ht⟩ := common_cons.mp hc
  obtain ⟨yt, hu⟩ := common_cons.mp ht
  have zt := (common_cons.mp hu).1
  have xy := rejection (x := x) (y := y) (hx y (by simp)) xt.1 yt.2
  have xz := pair (x := x) (y := z) (hx z (by simp)) xt.1 zt.2
  by_contra! hn
  simp only [weight] at hn
  have sz : vol z.bin < 2/3 := by linarith only [hn, xy, y.trunc t, x.bound]
  have sy : vol (through y.bin t) < 2/3 := by linarith only [hn, xz, y.trunc t, x.bound]
  have hybig : ∀ u ∈ through y.bin t, 1/3 < u.s := by
    intro u hu
    obtain ⟨hum, hut⟩ := Multiset.mem_filter.mp hu
    have hj := hy z (by simp) u hum t hut (fun a ha => zt.2.trans (z.early a ha))
    linarith only [hj, sz, z.trunc t]
  have hym : y.w ∈ through y.bin t := Multiset.mem_filter.mpr ⟨y.mem, yt.1⟩
  have hwb := hybig y.w hym
  have hp : Positive (through y.bin t) := positive_sub y.pos (Multiset.filter_le _ _)
  obtain ⟨r, heq⟩ := Multiset.exists_cons_of_mem hym
  rw [heq, vol_cons] at xy sy
  rw [heq] at hp hybig
  have hr : r = 0 := by
    by_contra hne
    obtain ⟨u, hu'⟩ := Multiset.exists_mem_of_ne_zero hne
    have hb := hybig u (Multiset.mem_cons.mpr (.inr hu'))
    have hvu := item_le (positive_sub hp (Multiset.le_cons_self r y.w)) hu'
    linarith only [hwb, sy, hb, hvu]
  rw [hr, vol_zero] at xy
  simp only [marks, vol_cons, vol_zero] at hv
  linarith only [hv, xy, z.pos z.w z.mem]

theorem group (l : List Marked) (h : Ordered l) (hf : Fits (marks l)) :
    7 * (l.length : ℝ) ≤ 7 + 9 * weight l := by
  obtain ⟨hv, t, hc⟩ := hf
  match l with
  | [] => norm_num [weight]
  | [x] =>
    have hn := volume_nonneg x.pos
    norm_num [weight]
    linarith
  | [x,y] =>
    have hp := pair (x := x) (y := y) ((List.pairwise_cons.mp h).1 y (by simp))
      (common_cons.mp hc).1.1 (common_cons.mp (common_cons.mp hc).2).1.2
    norm_num [weight]
    linarith [x.bound]
  | [x,y,z] =>
    have ht := triple x y z h hc hv
    norm_num only [List.length_cons, List.length_nil, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    linarith
  | x :: y :: z :: u :: l =>
    have hm := many x (y :: z :: u :: l) h hc hv (by simp)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end OBP.FF
