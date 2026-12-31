import RP.SF165.Rate.Strip

/-! The peak belongs to a single payer. Both the bonus and the correction
of that payer are evaluated before taking the vertex maximum. -/
namespace R65.Rate
open Cfg

variable {m : W3} {s f : Three ℚ} {k : Role} {P : Plan}

theorem peakR_plan (hm : m.Good) (s : ℚ) (pr wide half : Bool) (p : Three Plan) :
    peakR s pr wide half (Plan.avg m p) ≤ m.avg (fun i => peakR s pr wide half (p i)) := by
  simp only [peakR,W3.avg_sub,W3.avg_add,W3.avg_mul,W3.avg_div,W3.avg_ite,
    W3.avg_const hm,Plan.avg]
  refine sub_le_sub (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  split
  · exact W3.max_le hm le_rfl (m.avg_const hm 0).ge
  exact le_rfl

theorem peakS_plan (hm : m.Good) (s : ℚ) (wide : Bool) (p : Three Plan) :
    peakS s wide (Plan.avg m p) ≤ m.avg (fun i => peakS s wide (p i)) := by
  unfold peakS
  rw [W3.avg_sub,W3.avg_add]
  refine sub_le_sub (add_le_add ?_ (W3.max_le hm (m.avg_const hm 0).ge ?_)) ?_
  · unfold spend
    refine W3.max_le hm (W3.max_le hm ?_ ?_)
      (W3.max_le hm ?_ (W3.max_le hm ?_ ?_)) <;>
      simp only [Plan.avg,W3.avg_div,W3.avg_add,W3.avg_mul,W3.avg_const hm,le_refl]
  · simp only [Plan.avg,W3.avg_add,W3.avg_mul,le_refl]
  rw [W3.avg_ite]
  split
  · exact (m.avg_const hm 0).le
  apply W3.min_ge hm <;> simp only [Plan.avg,W3.avg_div,W3.avg_add,W3.avg_sub,le_refl]

theorem full_mem (k : Role) {p : Plan} (hp : p ∈ menu k) : p ∈ full := by
  unfold full primary
  cases k
  · exact List.mem_append.mpr (.inl hp)
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hp)))
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hp)))

theorem Permits.peakR_le (hp : Permits k P) (s : ℚ) (pr wide half : Bool) :
    peakR s pr wide half P ≤ upper full (peakR s pr wide half) := by
  induction hp with
  | atom ht => exact le_upper (full_mem k ht) _
  | combine hm _ ih => exact (peakR_plan hm s pr wide half _).trans (W3.avg_le hm ih)

theorem Permits.peakS_le (hp : Permits k P) (s : ℚ) (wide : Bool) :
    peakS s wide P ≤ upper full (peakS s wide) := by
  induction hp with
  | atom ht => exact le_upper (full_mem k ht) _
  | combine hm _ ih => exact (peakS_plan hm s wide _).trans (W3.avg_le hm ih)

theorem peakR_price (hm : m.Good) (s : Three ℚ) (pr wide half : Bool) (P : Plan) :
    peakR (m.avg s) pr wide half P =
      m.avg (fun i => peakR (s i) pr wide half P) := by
  simp only [peakR,W3.avg_sub,W3.avg_add,W3.avg_mul',W3.avg_ite,W3.avg_const hm]

theorem peakS_price (hm : m.Good) (s : Three ℚ) (wide : Bool) (P : Plan) :
    peakS (m.avg s) wide P ≤ m.avg (fun i => peakS (s i) wide P) := by
  unfold peakS
  rw [W3.avg_sub,W3.avg_add]
  refine sub_le_sub (add_le_add (m.avg_const hm _).ge (W3.max_le hm (m.avg_const hm _).ge ?_))
    (m.avg_const hm _).le
  simp only [W3.avg_add,W3.avg_mul',W3.avg_sub,W3.avg_const hm,le_refl]

theorem pairCost_max {p : Pair} (hp : p ∈ pairs) (s f : ℚ) (pr wide sender : Bool) :
    pairCost s f pr wide sender p ≤ pairMax s f pr wide sender := by
  let F := pairCost s f pr wide sender
  have aux (l : List Pair) (he : p ∈ l) :
      F p ≤ l.foldr (fun q z => max (F q) z) (-100) := by
    induction l with
    | nil => simp at he
    | cons q l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp he with rfl|ht
      · exact le_max_left _ _
      exact (ih ht).trans (le_max_right _ _)
  exact aux pairs hp

end R65.Rate
