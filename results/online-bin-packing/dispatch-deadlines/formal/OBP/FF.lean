import OBP.Basic
import OBP.FFGroup

/-!
Construction of First-Fit and the pointwise upper bound for every realization
of its rule. Use real comparisons and classical selection, without a claim
of executable exact-real arithmetic.
-/

noncomputable section
namespace OBP
namespace FF

theorem oldest (x : Item) (l : List Bin) (h : ∃ b ∈ l, Can b x) :
    ∃ p b q, l = p ++ b :: q ∧ Can b x ∧ ∀ c ∈ q, ¬Can c x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ht : ∃ c ∈ l, Can c x
    · obtain ⟨p, b, q, rfl, hb, hq⟩ := ih ht
      exact ⟨a :: p, b, q, rfl, hb, hq⟩
    · obtain ⟨b, hb, hc⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨[], b, l, rfl, hc, fun c hm hcan => ht ⟨c, hm, hcan⟩⟩
      · exact (ht ⟨b, hb, hc⟩).elim

theorem next_exists (x : Item) (l : List Bin) : ∃ r, FirstStep x l r := by
  by_cases h : ∃ b ∈ l, Can b x
  · obtain ⟨p, b, q, rfl, hb, hq⟩ := oldest x l h
    exact ⟨_, .reuse p b q hb hq⟩
  · exact ⟨_, .fresh l (fun b hb hc => h ⟨b, hb, hc⟩)⟩

def run : List Item → List Bin
  | [] => []
  | x :: xs => Classical.choose (next_exists x (run xs))

theorem step (x : Item) (xs : List Item) : FirstStep x (run xs) (run (x :: xs)) := by
  rw [run]
  exact Classical.choose_spec (next_exists x (run xs))

theorem legal {x : Item} {l r : List Bin} (h : FirstStep x l r) : Step x l r := by
  cases h with
  | fresh l _ => exact Step.fresh l
  | reuse p b q hc _ => exact Step.reuse p b q hc

end FF

def firstFit : Online where
  run := FF.run
  nil := rfl
  step x xs _ := FF.legal (FF.step x xs)

theorem firstFit_isFF : IsFF firstFit := fun x xs _ => FF.step x xs

namespace FF

/-- Rejection of the arriving item, using that every item already placed
has arrived by now. This includes all earlier arrivals at the same time. -/
theorem refused {x : Item} {b : Bin} (h : ¬Can b x)
    (past : ∀ y ∈ b, y.a ≤ x.a) (t : ℝ) (ha : x.a ≤ t) (hd : ∀ y ∈ b, t ≤ y.d) :
    1 < vol (through b t) + x.s := by
  have he : through b t = b := Multiset.filter_eq_self.mpr (fun y hy => (past y hy).trans ha)
  rw [he]
  exact lt_of_not_ge (fun hcap => h ⟨hcap, fun y hy => ha.trans (hd y hy)⟩)

/-- Adding to the older bin can only increase the load at a time cut. -/
theorem keep {a b : Bin} (h : Rejected a b) (x : Item) (hp : 0 < x.s) :
    Rejected a (x ::ₘ b) := by
  intro y hy t ha hd
  have hr := h y hy t ha (fun z hz => hd z (Multiset.mem_cons.mpr (.inr hz)))
  unfold through at hr ⊢
  by_cases ht : x.a ≤ t
  · rw [Multiset.filter_cons_of_pos (p := fun z : Item => z.a ≤ t) (a := x) b ht, vol_cons]
    linarith
  · rw [Multiset.filter_cons_of_neg (p := fun z : Item => z.a ≤ t) (a := x) b ht]
    exact hr

theorem update {x : Item} {l r : List Bin} (step' : FirstStep x l r)
    (hp : 0 < x.s) (past : ∀ b ∈ l, ∀ y ∈ b, y.a ≤ x.a) (h : l.Pairwise Rejected) :
    r.Pairwise Rejected := by
  cases step' with
  | fresh l hn =>
    refine List.pairwise_cons.mpr ⟨?_, h⟩
    intro b hb y hy
    obtain rfl := Multiset.mem_singleton.mp hy
    exact refused (hn b hb) (past b hb)
  | reuse p b q _ hn =>
    obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp h
    obtain ⟨hb, hq⟩ := List.pairwise_cons.mp hr
    refine List.pairwise_append.mpr ⟨hl, List.pairwise_cons.mpr ⟨?_, hq⟩, ?_⟩
    · intro c hc y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact refused (hn c hc) (past c (by simp [hc]))
      · exact hb c hc y hy
    · intro a ha c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact keep (hcross a ha b (by simp)) x hp
      · exact hcross a ha c (by simp [hc])

theorem subbin {b : Bin} {l : List Bin} (hb : b ∈ l) : b ≤ l.sum :=
  List.single_le_sum (fun _ _ => Multiset.zero_le _) _ hb

theorem invariant (A : Online) (hf : IsFF A) {xs : List Item} (h : Valid xs) :
    (A.run xs).Pairwise Rejected := by
  induction xs with
  | nil => simp [A.nil]
  | cons x xs ih =>
    apply update (hf x xs h) h.2.2.2.1 _ (ih h.1)
    intro b hb y hy
    apply h.2.1 y
    change y ∈ (xs : Bin)
    rw [← A.contents h.1]
    exact Multiset.mem_of_le (subbin hb) hy

theorem positive_input {xs : List Item} (h : Valid xs) : Positive (xs : Bin) := by
  induction xs with
  | nil => simp [Positive]
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp (Multiset.mem_coe.mp hy) with rfl | hy
    · exact h.2.2.2.1
    · exact ih h.1 y (Multiset.mem_coe.mpr hy)

theorem earliest (b : Bin) (h : b ≠ 0) : ∃ w ∈ b, ∀ y ∈ b, w.d ≤ y.d := by
  induction b using Multiset.induction_on with
  | empty => contradiction
  | cons a b ih =>
    by_cases he : b = 0
    · exact ⟨a, by simp, by simp [he]⟩
    obtain ⟨w, hw, hw'⟩ := ih he
    rcases le_total a.d w.d with ha | ha
    · refine ⟨a, by simp, ?_⟩
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact le_rfl
      · exact ha.trans (hw' y hy)
    · refine ⟨w, by simp [hw], ?_⟩
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact ha
      · exact hw' y hy

theorem mark_all (l : List Bin) (hne : ∀ b ∈ l, b ≠ 0) (hp : Positive l.sum) :
    ∃ v : List Marked, v.map Marked.bin = l ∧ marks v ≤ l.sum ∧ weight v = vol l.sum := by
  induction l with
  | nil => exact ⟨[], rfl, by simp [marks], by simp [weight]⟩
  | cons b l ih =>
    rw [List.sum_cons] at hp ⊢
    obtain ⟨v, hv, hm, hw⟩ := ih (fun c hc => hne c (by simp [hc]))
      (positive_sub hp (Multiset.le_add_left _ _))
    obtain ⟨w, hmem, hearly⟩ := earliest b (hne b (by simp))
    let x : Marked := ⟨b, w, hmem, hearly, positive_sub hp (Multiset.le_add_right _ _)⟩
    refine ⟨x :: v, by simp [x, hv], ?_, ?_⟩
    · rw [marks, ← Multiset.singleton_add]
      exact add_le_add (Multiset.singleton_le.mpr hmem) hm
    · simp [weight, x, hw]

/-- Allocate actual copies of equal-valued marks, preserving relative order
on both sides. Merely filtering by membership could count a copy twice. -/
theorem split_parts (l : List Marked) (s u : Bin) (h : marks l ≤ s + u) :
    ∃ a b : List Marked, a.Sublist l ∧ b.Sublist l ∧ marks a ≤ s ∧ marks b ≤ u ∧
      l.length = a.length + b.length ∧ l.Perm (a ++ b) := by
  induction l generalizing s u with
  | nil => exact ⟨[], [], .refl _, .refl _, Multiset.zero_le _, Multiset.zero_le _, rfl, .refl _⟩
  | cons x l ih =>
    rw [marks] at h
    have hm : x.w ∈ s + u := Multiset.mem_of_le h (by simp)
    rcases Multiset.mem_add.mp hm with hs | hu
    · obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hs
      rw [Multiset.cons_add, Multiset.cons_le_cons_iff] at h
      obtain ⟨a, b, ha, hb, sa, sb, hl, hw⟩ := ih r u h
      refine ⟨x :: a, b, ha.cons_cons x, hb.cons x, Multiset.cons_le_cons _ sa, sb, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · exact hw.cons x
    · obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hu
      rw [Multiset.add_cons, Multiset.cons_le_cons_iff] at h
      obtain ⟨a, b, ha, hb, sa, sb, hl, hw⟩ := ih s r h
      refine ⟨a, x :: b, ha.cons x, hb.cons_cons x, sa, Multiset.cons_le_cons _ sb, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · exact (hw.cons x).trans (List.perm_middle.symm)

theorem split_marks (l : List Marked) (s u : Bin) (h : marks l ≤ s + u) :
    ∃ a b : List Marked, a.Sublist l ∧ b.Sublist l ∧ marks a ≤ s ∧ marks b ≤ u ∧
      l.length = a.length + b.length ∧ weight l = weight a + weight b := by
  obtain ⟨a,b,ha,hb,sa,sb,hl,e⟩ := split_parts l s u h
  have eq (v : List Marked) : weight v = (v.map (fun x => vol x.bin)).sum := by
    induction v with
    | nil => rfl
    | cons _ _ ih => simp [weight,ih]
  exact ⟨a,b,ha,hb,sa,sb,hl,by rw [eq,eq,eq,(e.map _).sum_eq,List.map_append,List.sum_append]⟩

theorem charge {n : ℕ} {s : Bin} (h : Pack n s) (hp : Positive s)
    (l : List Marked) (ho : Ordered l) (hm : marks l ≤ s) :
    7 * (l.length : ℝ) ≤ 7 * n + 9 * weight l := by
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => simp [weight]
    | cons x l => simp [marks] at hm
  | @add n s b hf _ ih =>
    obtain ⟨a, c, ha, hc, sa, sc, hl, hw⟩ := split_marks l b s hm
    obtain ⟨hv, t, ht⟩ := hf
    have hfits : Fits (marks a) :=
      ⟨(volume_le (positive_sub hp (Multiset.le_add_right _ _)) sa).trans hv, t,
        fun x hx => ht x (Multiset.mem_of_le sa hx)⟩
    have hg := group a (ho.sublist ha) hfits
    have hi := ih (positive_sub hp (Multiset.le_add_left _ _)) c (ho.sublist hc) sc
    rw [hl, hw, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith

end FF

/-- The charging proof retains the volume-sensitive estimate. -/
theorem ff_charge (A : Online) (h : IsFF A) (xs : List Item) (hv : Valid xs) :
    7 * (cost A xs : ℝ) ≤ 7 * opt xs + 9 * vol (xs : Bin) := by
  have hp := FF.positive_input hv
  obtain ⟨l, hl, hm, hw⟩ := FF.mark_all (A.run xs)
    (fun b hb => (A.good hv b hb).1) (by rw [A.contents hv]; exact hp)
  have ho := FF.invariant A h hv
  rw [← hl, List.pairwise_map] at ho
  rw [A.contents hv] at hm hw
  have hc := FF.charge (opt_pack hv) hp l ho hm
  rw [cost, ← hl, List.length_map, ← hw]
  exact hc

theorem ff_upper (A : Online) (h : IsFF A) (xs : List Item) (hv : Valid xs) :
    7 * (cost A xs : ℝ) ≤ 16 * (opt xs : ℝ) := by
  linarith only [ff_charge A h xs hv, (opt_pack hv).volume]

theorem upper : Upper := ⟨⟨firstFit, firstFit_isFF⟩, ff_upper⟩

end OBP
