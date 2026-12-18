import RP.SF85.WalkDecision

/-! §6.4. Parity retirement by the cut that would witness an unsatisfied
demand. There is no equality between preserving unnamed rank and serving D. -/
namespace R85
open Finset

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  have lt := ZMod.val_lt x
  rcases (show x.val = 0 ∨ x.val = 1 by omega) with h|h
  · left
    exact (ZMod.val_injective 2) (h.trans ZMod.val_zero.symm)
  · right
    exact (ZMod.val_injective 2) (h.trans (ZMod.val_one 2).symm)

def pair {D : Type} [Fintype D] (s m : D → Bit) : Bit := ∑ d, s d * m d

namespace Net
variable {V E D : Type} [DecidableEq E] (g : Net V E D)
variable {P F R Q : Finset E}

/-- A row indexed by an original edge ID records the users of that edge.
Only cuts of the actual quotient by P are required. -/
def Routing (P F : Finset E) (s : E → D → Bit) : Prop :=
  ∀ l : V → Bit, g.closed P l → ∀ d, g.sig l d = ∑ e ∈ F, g.jump l e * s e d

theorem walk_routes {x y : V} (hw : g.walk (P ∪ F) x y) :
    ∃ w : E → Bit, ∀ l : V → Bit, g.closed P l →
      l x - l y = ∑ e ∈ F, g.jump l e * w e := by
  unfold walk at hw
  induction hw with
  | refl => exact ⟨fun _ => 0,by intros; simp⟩
  | @snoc a b _ step ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨i,hi,hxy⟩ := step
    change g.ends i = (a,b) ∨ g.ends i = (b,a) at hxy
    have hi' : i ∈ P ∪ F := by simpa [paid] using hi
    rcases mem_union.mp hi' with hP|hF
    · refine ⟨w,?_⟩
      intro l hl
      have eq := hl i hP
      have he : l a = l b := by
        rcases hxy with ha|ha
        · simpa [ha] using eq
        · simpa [ha] using eq.symm
      rw [← he,hw l hl]
    · have ex : ∃ t : Bit, ∀ l : V → Bit, l a - l b = g.jump l i * t := by
        rcases hxy with ha|ha
        · exact ⟨1,fun l => by simp [jump,ha]⟩
        · exact ⟨-1,fun l => by simp only [jump,ha]; ring⟩
      obtain ⟨t,ht⟩ := ex
      refine ⟨fun j => w j + if j=i then t else 0,?_⟩
      intro l hl
      simp only [mul_add,sum_add_distrib, ← hw l hl]
      have add : (∑ j ∈ F, g.jump l j * (if j=i then t else 0)) = g.jump l i * t := by
        rw [sum_eq_single_of_mem i hF]
        · simp
        · intro j _ hj
          simp [hj]
      rw [add,← ht]
      ring

theorem routes_of_completion (h : g.completes P F) : ∃ s, g.Routing P F s := by
  have H := fun d => g.walk_routes (P:=P) (F:=F) (h d)
  choose w hw using H
  exact ⟨fun e d => w d e,fun l hl d => hw d l hl⟩

theorem completion_of_routes {s : E → D → Bit} (h : g.Routing P F s) : g.completes P F := by
  apply g.serves_iff.mpr
  intro l hl
  obtain ⟨hp,hf⟩ := g.closed_union.mp hl
  funext d
  rw [h l hp d]
  exact sum_eq_zero fun e he => by simp [jump,hf e he]

omit [DecidableEq E] in
/-- Every true edge of a single crossing has exactly the full demand signature. -/
theorem unique_row {s : E → D → Bit} (h : g.Routing P F s) {e : E} (he : e ∈ F)
    {l : V → Bit} (hp : g.closed P l) (hne : g.jump l e ≠ 0)
    (ho : ∀ i ∈ F, i ≠ e → g.jump l i = 0) :
    g.sig l = s e := by
  funext d
  rw [h l hp d,sum_eq_single_of_mem e he]
  · rw [(bit_cases _).resolve_left hne,one_mul]
  · intro i hi hne'
    rw [ho i hi hne',zero_mul]

variable [Fintype D]

/-- True binary edge witness. The prefix P may be used for free precisely
because the equations are tested only on unions of its components. -/
def realizes (P Q : Finset E) (m : D → Bit) : Prop :=
  ∃ r' : E → Bit, ∀ l : V → Bit, g.closed P l →
    pair (g.sig l) m = ∑ e ∈ Q, g.jump l e * r' e

omit [DecidableEq E] in
theorem mask_orthogonal {m : D → Bit} (h : g.realizes P Q m)
    {l : V → Bit} (hp : g.closed P l) (hq : g.closed Q l) :
    pair (g.sig l) m = 0 := by
  obtain ⟨_,h⟩ := h
  rw [h l hp]
  exact sum_eq_zero fun e he => by simp [jump,hq e he]

omit [DecidableEq E] in
theorem project_mask {s : E → D → Bit} (h : g.Routing P F s) (m : D → Bit) :
    g.realizes P F m := by
  refine ⟨fun e => pair (s e) m,?_⟩
  intro l hl
  unfold pair
  simp only [h l hl, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Zero kernel of the measurement map on the span of the retired rows.
Dependence *between* these rows is allowed. -/
def Decodes {ι : Type} (m : ι → D → Bit) (s : E → D → Bit) (R : Finset E) : Prop :=
  ∀ a : E → Bit,
    (∀ j, pair (fun d => ∑ e ∈ R, a e * s e d) (m j) = 0) →
    ∀ d, ∑ e ∈ R, a e * s e d = 0

/-- Actual post-purchase feasibility of every named demand. A separating
physical cut would give a nonzero row in the kernel of the projection. -/
theorem retire {ι : Type} {m : ι → D → Bit} {s : E → D → Bit}
    (routes : g.Routing P F s) (sub : R ⊆ F) (phys : ∀ j, g.realizes P Q (m j))
    (decode : Decodes m s R) :
    g.completes (P ∪ Q) (F \ R) := by
  apply g.serves_iff.mpr
  intro l hl
  obtain ⟨hpq,hrest⟩ := g.closed_union.mp hl
  obtain ⟨hp,hq⟩ := g.closed_union.mp hpq
  have eq : g.sig l = fun d => ∑ e ∈ R, g.jump l e * s e d := by
    funext d
    rw [routes l hp d]
    apply Eq.symm
    apply sum_subset sub
    intro e he hn
    simp [jump,hrest e (mem_sdiff.mpr ⟨he,hn⟩)]
  rw [eq]
  apply funext
  apply decode (g.jump l)
  intro j
  rw [← eq]
  exact g.mask_orthogonal (phys j) hp hq

theorem retire_bill {ι : Type} {m : ι → D → Bit} {s : E → D → Bit}
    (routes : g.Routing P F s) (sub : R ⊆ F) (phys : ∀ j, g.realizes P Q (m j))
    (decode : Decodes m s R) :
    ∃ H ⊆ F \ (P ∪ Q), g.completes (P ∪ Q) H ∧ g.bill H + g.bill R ≤ g.bill F := by
  have h := g.retire routes sub phys decode
  refine ⟨(F \ R) \ (P ∪ Q),?_,g.completes_trim h,?_⟩
  · exact sdiff_subset_sdiff (sdiff_subset) (Subset.refl _)
  · exact (add_le_add_left (g.bill_mono sdiff_subset) _).trans_eq (g.bill_diff sub)

end Net
end R85
