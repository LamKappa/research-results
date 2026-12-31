import RP.SF167.Closure
/-! Both closure perturbations use the same maximizing set and the
same physical comparison. The classifying bits never enter the algorithm. -/
namespace R67.Price
open Finset
open scoped Classical
noncomputable section
structure Split (I : Type) where
  known : I → Bool
  pure : I → Bool
namespace Split
variable {I : Type} (C : Split I)
def early (i : I) := C.known i = false ∧ C.pure i = true
def basic (i : I) := C.known i = true ∧ C.pure i = true
def mixed (i : I) := C.pure i = false
end Split

namespace Board
variable {I : Type} [DecidableEq I] (M : Board I) (T : Atlas)
  (C : Split I) (A : Finset I)

def knownRows := M.eligible.filter fun i => C.known i = true
def _root_.R67.Price.Split.delete (C : Split I) (A : Finset I) := A.filter fun i => C.known i = true
def add := A ∪ (M.eligible.filter C.basic)
def exception (i : I) := C.early i ∧ M.hit (M.knownRows C) i
def lost (i : I) := C.basic i ∧ i ∉ M.eligible
def bad (i : I) := if M.exception C i then M.rightCost T i else 0
def missing (i : I) := if M.lost C i then M.rightCost T i else 0

def taken (i : I) :=
  if i ∈ A ∧ C.known i = false then
    M.leftPrice T i - (if C.pure i then M.rightCost T i else 0)
  else 0
def received (i : I) :=
  if C.early i ∧ M.hit A i ∧ i ∉ A then M.rightCost T i else 0
def lent (i : I) :=
  if C.mixed i ∧ ¬M.hit A i then M.rightCost T i else 0
def bonus (i : I) :=
  if i ∈ M.eligible ∧ C.basic i ∧ i ∉ A then
    M.leftPrice T i - (if M.hit A i then 0 else M.rightCost T i)
  else 0
def growth (Z : Finset I) (i : I) := M.term T A i - M.term T Z i

theorem max_sum (ha : M.Optimal T A) {Z : Finset I} (hz : Z ⊆ M.eligible) :
    0 ≤ ∑ j ∈ M.rows, M.growth T A Z j := by
  unfold growth
  rw [sum_sub_distrib]
  exact sub_nonneg.mpr (ha.2 _ hz)

theorem drop_point (ha : A ⊆ M.eligible) {i : I} (hi : i ∈ M.rows) :
    M.growth T A (C.delete A) i + M.received T C A i ≤ M.taken T C A i + M.bad T C i := by
  have h1 : M.hit (C.delete A) i → M.hit A i := fun e => M.hit_mono e (filter_subset _ _)
  have h2 : M.hit (C.delete A) i → M.hit (M.knownRows C) i := fun e =>
    M.hit_mono e (filter_subset_filter _ ha)
  have h3 : i ∈ A → M.hit A i := fun h => M.hit_self ha h
  have hn := M.right_nn T hi
  have hb : 0 ≤ M.bad T C i := by unfold bad;split <;> first | exact hn | rfl
  have hx : C.early i → M.hit (C.delete A) i → M.bad T C i = M.rightCost T i :=
    fun e h => ite_eq_left ⟨e,h2 h⟩
  unfold growth term received taken
  simp only [Split.delete,mem_filter]
  by_cases he : i ∈ A
  · have hk := h3 he
    simp only [he,hk,ite_true,not_true_eq_false,and_false,ite_false,true_and]
    by_cases h : C.known i = true
    · have ht : M.hit (C.delete A) i :=
        M.hit_self ((filter_subset _ _).trans ha) (mem_filter.mpr ⟨he,h⟩)
      simp only [Split.delete] at ht
      simp [h,ht,hb]
    have hv := Bool.eq_false_iff.mpr h
    simp only [hv,Bool.false_eq_true,ite_true,ite_false]
    by_cases hu : M.hit (C.delete A) i
    · by_cases hp : C.pure i = true
      · have hr := hx ⟨hv,hp⟩ hu
        simp only [Split.delete] at hu
        simp [hp,hu,hr]
      simp only [Split.delete] at hu
      simp [hp,hu,hb]
    simp only [Split.delete] at hu
    simp only [hu,ite_false]
    split <;> linarith
  simp only [he,ite_false,false_and,not_false_eq_true,and_true]
  by_cases hs : M.hit (C.delete A) i
  · have ht := h1 hs
    by_cases hp : C.early i
    · have hr := hx hp hs
      simp only [Split.delete] at hs
      simp [ht,hp,hr,hs]
    simp only [Split.delete] at hs
    simp [ht,hp,hb,hs]
  simp only [Split.delete] at hs
  by_cases hk : M.hit A i
  · simp only [hk,hs,ite_false,ite_true,and_true]
    split <;> linarith
  simp [hk,hs,hb]

theorem add_point {i : I} (hi : i ∈ M.rows) :
    M.growth T A (M.add C A) i + M.bonus T C A i ≤
      M.lent T C A i + M.bad T C i + M.missing T C i := by
  have hh : M.hit A i → M.hit (M.add C A) i :=
    fun h => M.hit_mono h subset_union_left
  have hp : i ∈ M.eligible → C.basic i → M.hit (M.add C A) i :=
    fun he h => ⟨i,mem_union_right _ (mem_filter.mpr ⟨he,h⟩),M.self i he⟩
  have hn := M.right_nn T hi
  have hb : 0 ≤ M.bad T C i := by unfold bad;split <;> first | exact hn | rfl
  have hm : 0 ≤ M.missing T C i := by unfold missing;split <;> first | exact hn | rfl
  have hl : 0 ≤ M.lent T C A i := by unfold lent;split <;> first | exact hn | rfl
  have hz : (if i ∈ M.add C A then M.leftPrice T i else 0) =
      (if i ∈ A then M.leftPrice T i else 0) +
      (if i ∈ M.eligible ∧ C.basic i ∧ i ∉ A then M.leftPrice T i else 0) := by
    simp only [add,mem_union,mem_filter]
    by_cases he : i ∈ A <;> simp [he]
  unfold growth term bonus
  rw [hz]
  by_cases he : M.hit A i
  · simp only [he,hh he,ite_true,sub_zero]
    linarith only [hb,hm,hl]
  simp only [he,ite_false]
  by_cases hr : M.hit (M.add C A) i
  · rw [ite_eq_left hr]
    by_cases h : i ∈ M.eligible ∧ C.basic i ∧ i ∉ A
    · rw [ite_eq_left h,ite_eq_left h];linarith only [hl,hb,hm]
    · simp only [h,ite_false]
      have ht : M.hit (M.knownRows C) i := by
        obtain ⟨v,hv,he'⟩ := hr
        have hx := (mem_union.mp hv).resolve_left (fun hm => he ⟨_,hm,he'⟩)
        exact ⟨_,mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩,he'⟩
      by_cases hu : C.mixed i
      · rw [show M.lent T C A i = _ from ite_eq_left ⟨hu,he⟩]
        linarith only [hb,hm]
      have hpu : C.pure i = true := by unfold Split.mixed at hu;simpa using hu
      by_cases hk : C.known i = false
      · rw [show M.bad T C i = _ from ite_eq_left ⟨⟨hk,hpu⟩,ht⟩]
        linarith only [hl,hm]
      have hbk : C.basic i := ⟨by simpa using hk,hpu⟩
      have hi' : i ∉ M.eligible := by
        intro hv
        by_cases h₀ : i ∈ A
        · exact he ⟨_,h₀,M.self _ hv⟩
        exact h ⟨hv,hbk,h₀⟩
      rw [show M.missing T C i = _ from ite_eq_left ⟨hbk,hi'⟩]
      linarith only [hb,hl]
  rw [ite_eq_right hr]
  have hx : ¬(i ∈ M.eligible ∧ C.basic i ∧ i ∉ A) := fun h => hr (hp h.1 h.2.1)
  simp only [hx,ite_false]
  linarith only [hl,hb,hm]
end Board
end
end R67.Price
