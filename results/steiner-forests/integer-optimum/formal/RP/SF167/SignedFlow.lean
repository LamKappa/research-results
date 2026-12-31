import RP.SF167.Snapshots
/-! Commodity capacities on a physical prefix, with one variable per
orientation difference. No aggregation of different demands. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq E] (g : Net V E D)
  {P H : Finset E} {l : V → Bit}

def delta (l : V → Bit) (e : E) : ℚ :=
  oneBit (l (g.ends e).1) - oneBit (l (g.ends e).2)

def required (l : V → Bit) (d : D) : ℚ :=
  oneBit (l (g.ask d).1) - oneBit (l (g.ask d).2)

omit [DecidableEq E] in
theorem abs_delta (l : V → Bit) (e : E) : |g.delta l e| = g.cap l e := by
  have h : ∀ x y : Bit, |oneBit x - oneBit y| = if x-y=0 then 0 else 1 := by
    intro x y
    rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
      norm_num [oneBit,sub_eq_zero]
  exact h _ _

omit [DecidableEq E] in
theorem abs_required (l : V → Bit) (d : D) :
    |g.required l d| = if g.sig l d=0 then 0 else 1 := by
  unfold required sig
  rcases bit_cases (l (g.ask d).1) with h1|h1 <;>
    rcases bit_cases (l (g.ask d).2) with h2|h2 <;> norm_num [h1,h2,oneBit,sub_eq_zero]

theorem real_route {x y : V} (hw : g.walk (P ∪ H) x y) :
    ∃ r : E → ℚ, ∀ l, g.closed P l →
      oneBit (l x) - oneBit (l y) = ∑ e ∈ H, g.delta l e * r e := by
  unfold walk at hw
  induction hw with
  | refl => exact ⟨fun _ => 0,by intros; simp⟩
  | @snoc a b _ step ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨i,hi,hxy⟩ := step
    change g.ends i = (a,b) ∨ g.ends i = (b,a) at hxy
    have hi' : i ∈ P ∪ H := by simpa [paid] using hi
    rcases mem_union.mp hi' with hP|hF
    · refine ⟨w,?_⟩
      intro l hl
      have eq := hl i hP
      have he : l a = l b := by
        rcases hxy with ha|ha
        · simpa [ha] using eq
        · simpa [ha] using eq.symm
      rw [← he,hw l hl]
    · have ex : ∃ t : ℚ, ∀ l : V → Bit, oneBit (l a) - oneBit (l b) = g.delta l i * t := by
        rcases hxy with ha|ha
        · exact ⟨1,fun l => by simp [delta,ha]⟩
        · exact ⟨-1,fun l => by simp only [delta,ha]; ring⟩
      obtain ⟨t,ht⟩ := ex
      refine ⟨fun j => w j + if j=i then t else 0,?_⟩
      intro l hl
      simp only [mul_add,sum_add_distrib, ← hw l hl]
      have add : (∑ j ∈ H, g.delta l j * (if j=i then t else 0)) = g.delta l i * t := by
        rw [sum_eq_single_of_mem i hF]
        · simp
        · intro j _ hj
          simp [hj]
      rw [add,← ht]
      ring

variable [Fintype E]
structure Supports (P : Finset E) (x : E → ℚ) : Prop where
  nn : ∀ i, 0 ≤ x i
  ub : ∀ i, x i ≤ 1
  paid : ∀ i, g.walk P (g.ends i).1 (g.ends i).2 → x i = 0
  routes : ∀ d, ∃ f : E → ℚ, (∀ i, |f i| ≤ x i) ∧
    ∀ l, g.closed P l → g.required l d = ∑ i, g.delta l i * f i

theorem integral_flow (h : g.Minimal P H) :
    g.Supports P (paidBits H) := by
  refine ⟨fun i => by unfold paidBits; split <;> norm_num,
    fun i => by unfold paidBits; split <;> norm_num,?_,?_⟩
  · intro i hi
    by_cases hm : i ∈ H
    · obtain ⟨l,hp,_,hj,_⟩ := g.min_cut h hm
      simp [jump,g.walk_const hi hp] at hj
    · exact ite_eq_right hm
  intro d
  obtain ⟨f,hf⟩ := g.real_route (P:=P) (H:=H) (h.serves d)
  refine ⟨fun i => if i ∈ H then f i else 0,?_,?_⟩
  · intro i
    by_cases hi : i ∈ H
    · obtain ⟨l,hp,hc,hj,_⟩ := g.min_cut h hi
      have eq : g.required l d = g.delta l i * f i := by
        refine (hf l hp).trans (sum_eq_single_of_mem i hi ?_)
        intro j hj hn
        simp [delta,hc _ (mem_erase.mpr ⟨hn,hj⟩)]
      have he := g.abs_required l d
      rw [eq,abs_mul,abs_delta,cap,hj,ite_eq_right one_ne_zero,one_mul] at he
      simp only [paidBits,ite_eq_left hi,he]
      split <;> norm_num
    · simp [paidBits,hi]
  · intro l hl
    simp only [mul_ite,mul_zero,sum_ite_mem,univ_inter]
    exact hf l hl

theorem flow_cut {x : E → ℚ} (hx : g.Supports P x) : g.Covers P x := by
  refine ⟨hx.nn,?_⟩
  intro l hl hn
  obtain ⟨d,hd⟩ : ∃ d, g.sig l d ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨f,hf,h1⟩ := hx.routes d
  have he := g.abs_required l d
  rw [h1 l hl,ite_eq_right hd] at he
  rw [← he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,g.abs_delta]
  exact mul_le_mul_of_nonneg_left (hf _) (g.cap_nn _ _)
end
end R67.Net
