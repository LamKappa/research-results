import RP.SF167.SignedFlow
/-! Exactly one balance per physical block for each named commodity suffices.
We allow a redundant copy of the same balance for each original vertex. -/
namespace R67.Net
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]
    (g : Net V E D) {P : Finset E}

def balance (P : Finset E) (d : D) (f : E → ℚ) :=
  ∀ v, g.required (tag (g.block P v)) d = ∑ i, g.delta (tag (g.block P v)) i * f i

def flags (P : Finset E) (l : V → Bit) :=
  (g.parts P).filter fun S => ∃ v ∈ S, l v = 1

omit [Fintype E] in
theorem flag_recover {l : V → Bit} (hl : g.closed P l) (v : V) :
    ∑ S ∈ g.flags P l, oneBit (tag S v) = oneBit (l v) := by
  have h1 : g.block P v ∈ g.flags P l ↔ l v = 1 := by
    constructor
    · intro h
      obtain ⟨_,w,hw,he⟩ := mem_filter.mp h
      exact (g.walk_const (g.in_block.mp hw) hl).symm.trans he
    · intro h
      exact mem_filter.mpr ⟨g.mem_parts _ _,v,g.block_self _ _,h⟩
  have h0 : ∀ S ∈ g.flags P l, oneBit (tag S v) =
        if S = g.block P v then 1 else 0 := by
    intro S hs
    simp only [tag,g.eq_of_in_part (mem_filter.mp hs).1]
    split <;> simp [oneBit]
  rw [sum_congr rfl h0,sum_ite_eq']
  simp only [h1]
  rcases bit_cases (l v) with h|h <;> simp [h,oneBit]

theorem balance_iff {d : D} {f : E → ℚ} :
    g.balance P d f ↔ ∀ l : V → Bit, g.closed P l →
      g.required l d = ∑ i, g.delta l i * f i := by
  constructor
  · intro hb l hl
    have ha : ∀ S ∈ g.flags P l, g.required (tag S) d = ∑ i, g.delta (tag S) i * f i := by
      intro S hs
      obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hs).1
      exact hb v
    have he := sum_congr rfl ha
    rw [sum_comm (s:=g.flags P l) (t:=univ)] at he
    simp only [← sum_mul,required,delta,sum_sub_distrib,g.flag_recover hl] at he
    exact he
  · intro hall v
    exact hall _ (g.const_part (g.mem_parts P v))

theorem finite_rows {x : E → ℚ} :
    g.Supports P x ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ i, g.walk P (g.ends i).1 (g.ends i).2 → x i = 0) ∧
      ∀ d, ∃ f : E → ℚ, (∀ i, -x i ≤ f i ∧ f i ≤ x i) ∧ g.balance P d f := by
  constructor
  · intro h
    refine ⟨fun i => ⟨h.nn i,h.ub i⟩,h.paid,?_⟩
    intro d
    obtain ⟨f,he,hf⟩ := h.routes d
    exact ⟨f,fun i => abs_le.mp (he i), g.balance_iff.mpr hf⟩
  · rintro ⟨h1,h2,h3⟩
    refine ⟨fun i => (h1 i).1,fun i => (h1 i).2,h2,?_⟩
    intro d
    obtain ⟨f,hf,hb⟩ := h3 d
    exact ⟨f,fun i => abs_le.mpr (hf i),g.balance_iff.mp hb⟩

end
end R67.Net
