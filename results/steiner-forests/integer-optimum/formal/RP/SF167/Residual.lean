import RP.SF167.Parity

/-! One ground set of persistent edge IDs. Buying more material changes only
the contracted partition, never the list of obligations. -/
namespace R67.Net
open Finset
variable {V E D : Type} [DecidableEq E] (g : Net V E D)
variable {P F R Q : Finset E}

def partitionEq (P Q : Finset E) : Prop := ∀ x y, g.walk P x y ↔ g.walk Q x y

theorem closed_equiv (h : g.partitionEq P Q) (l : V → Bit) :
    g.closed P l ↔ g.closed Q l := by
  constructor
  · intro hp e he
    apply g.walk_const ((h _ _).mpr _) hp
    exact .snoc .refl ⟨e,by simp [paid,he], Or.inl rfl⟩
  · intro hq e he
    apply g.walk_const ((h _ _).mp _) hq
    exact .snoc .refl ⟨e,by simp [paid,he], Or.inl rfl⟩

theorem partition_add (h : g.partitionEq P Q) (R : Finset E) :
    g.partitionEq (P ∪ R) (Q ∪ R) := by
  intro x y
  simp only [walk_iff_cut,closed_union,g.closed_equiv h]

theorem same_completion (h : g.partitionEq P Q) (R : Finset E) :
    g.completes P R ↔ g.completes Q R := by
  unfold completes serves
  exact forall_congr' fun d => g.partition_add h R (g.ask d).1 (g.ask d).2

theorem same_mask [Fintype D] (h : g.partitionEq P Q) (R : Finset E) (m : D → Bit) :
    g.realizes P R m ↔ g.realizes Q R m := by
  simp only [realizes,g.closed_equiv h]

/-- No edge whose ends have already coalesced has to be bought again. -/
noncomputable def crossing (P Q : Finset E) : Finset E := by
  classical
  exact Q.filter fun e => ¬g.walk P (g.ends e).1 (g.ends e).2

theorem mem_crossing (P Q : Finset E) (e : E) :
    e ∈ g.crossing P Q ↔ e ∈ Q ∧ ¬g.walk P (g.ends e).1 (g.ends e).2 := by
  classical
  simp [crossing]

theorem crossing_shrink (P Q : Finset E) :
    g.crossing P Q ⊆ Q \ P := by
  intro i hi
  obtain ⟨hQ,hP⟩ := (g.mem_crossing _ _ _).mp hi
  apply mem_sdiff.mpr
  refine ⟨hQ,fun hp => hP ?_⟩
  exact .snoc .refl ⟨i,by simp [paid,hp], Or.inl rfl⟩

theorem crossing_lift (P Q : Finset E) :
    g.partitionEq (P ∪ g.crossing P Q) (P ∪ Q) := by
  intro x y
  constructor
  · intro h
    exact g.lift_walk h (union_subset_union (Subset.refl _) ((g.crossing_shrink P Q).trans sdiff_subset))
  · intro h
    apply g.walk_iff_cut.mpr
    intro l hl
    obtain ⟨hp,hc⟩ := g.closed_union.mp hl
    apply g.walk_const h
    refine g.closed_union.mpr ⟨hp,?_⟩
    intro e he
    by_cases hw : g.walk P (g.ends e).1 (g.ends e).2
    · exact g.walk_const hw hp
    · exact hc e ((g.mem_crossing _ _ _).mpr ⟨he,hw⟩)

theorem mask_trim [Fintype D] {m : D → Bit} (h : g.realizes P Q m) :
    g.realizes P (g.crossing P Q) m := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w,?_⟩
  intro l hl
  rw [hw l hl]
  symm
  apply sum_subset ((g.crossing_shrink P Q).trans sdiff_subset)
  intro i hi hn
  have hwl : g.walk P (g.ends i).1 (g.ends i).2 := by
    by_contra h'
    exact hn ((g.mem_crossing P Q i).mpr ⟨hi,h'⟩)
  simp [jump,g.walk_const hwl hl]

theorem completion_project (h : g.completes P Q) :
    g.completes P (g.crossing P Q) := by
  intro d
  exact (g.crossing_lift P Q _ _).mpr (h d)

variable [Fintype E]
noncomputable def opt (P : Finset E) : ℚ := by
  classical
  exact if h : g.possible then g.bill ((g.has_cheapest h P).choose) else 0

theorem opt_cert (hg : g.possible) (P : Finset E) :
    ∃ F, g.cheapest P F ∧ Disjoint P F ∧ g.bill F = g.opt P := by
  classical
  let h := g.has_cheapest hg P
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2,by simp [opt,hg]⟩

theorem opt_le (h : g.completes P F) : g.opt P ≤ g.bill F := by
  have hg : g.possible := g.possible_iff.mpr ⟨_,h⟩
  obtain ⟨_,hf,_,he⟩ := g.opt_cert hg P
  exact he ▸ hf.2 F h

theorem opt_nonneg (P : Finset E) : 0 ≤ g.opt P := by
  classical
  unfold opt
  split
  · exact g.bill_nn _
  · exact le_rfl

theorem opt_same (h : g.partitionEq P Q) : g.opt P = g.opt Q := by
  classical
  by_cases hg : g.possible
  · obtain ⟨A,ha,_,ea⟩ := g.opt_cert hg P
    obtain ⟨B,hb,_,eb⟩ := g.opt_cert hg Q
    exact le_antisymm
      ((g.opt_le ((g.same_completion h B).mpr hb.1)).trans_eq eb)
      ((g.opt_le ((g.same_completion h A).mp ha.1)).trans_eq ea)
  · simp [opt,hg]

theorem opt_anti (P Q : Finset E) : g.opt (P ∪ Q) ≤ g.opt P := by
  classical
  by_cases hg : g.possible
  · obtain ⟨F,hf,_,he⟩ := g.opt_cert hg P
    exact (g.opt_le (g.completes_monotone hf.1 Q)).trans_eq he
  · simp [opt,hg]

theorem opt_subadd (hg : g.possible) (P Q : Finset E) :
    g.opt P ≤ g.bill Q + g.opt (P ∪ Q) := by
  obtain ⟨F,hf,_,he⟩ := g.opt_cert hg (P ∪ Q)
  exact (g.opt_le (g.completes_add hf.1)).trans ((g.union_le _ _).trans_eq (by rw [he]))

theorem retire_value [Fintype D] {ι : Type} {m : ι → D → Bit} {s : E → D → Bit}
    (routes : g.Routing P F s) (sub : R ⊆ F) (phys : ∀ j, g.realizes P Q (m j))
    (decode : Decodes m s R) :
    g.opt (P ∪ Q) + g.bill R ≤ g.bill F := by
  obtain ⟨A,_,hf,hc⟩ := g.retire_bill routes sub phys decode
  linarith [g.opt_le hf]

/-- First contract *all* free IDs. Existing demands and parallel IDs are retained. -/
def free : Finset E := univ.filter fun i => g.cost i = 0

omit [DecidableEq E] in
theorem in_free (e : E) : e ∈ g.free ↔ g.cost e = 0 := by
  classical
  simp [free]

omit [DecidableEq E] in
theorem free_zero : g.bill g.free = 0 := sum_eq_zero fun e he => (g.in_free e).mp he

theorem free_opt (hg : g.possible) : g.opt g.free = g.opt ∅ := by
  have h := g.opt_anti ∅ g.free
  have h' := g.opt_subadd hg ∅ g.free
  simp only [empty_union,free_zero,zero_add] at h h'
  exact le_antisymm h h'

theorem opt_zero (hg : g.possible) :
    g.opt ∅ = 0 ↔ g.serves g.free := by
  constructor
  · intro h
    obtain ⟨F,hf,_,he⟩ := g.opt_cert hg ∅
    have sub : F ⊆ g.free := by
      intro i hi
      apply (g.in_free i).mpr
      apply le_antisymm _ (g.nn i)
      have h1 := g.bill_mono (singleton_subset_iff.mpr hi)
      simpa [bill] using h1.trans_eq (he.trans h)
    exact g.lift_serves (by simpa [completes] using hf.1 : g.serves F) sub
  · intro h
    have hc : g.completes ∅ g.free := by simpa [completes] using h
    exact le_antisymm ((g.opt_le hc).trans_eq g.free_zero) (g.opt_nonneg ∅)
end R67.Net
