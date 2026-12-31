import RP.SF165.Rate.Posterior
import RP.SF167.Levels

/-! A single common cut produces all the ordered actions of one posterior.
The evaluation is exact also for fractions zero and one. -/
namespace R65.Smooth
noncomputable section
open Rate Finset R67

def rounded (p t : ℚ) : ℕ := if t ≤ fraction p then segment p + 1 else segment p
def pick (p q t : ℚ) := index (rounded p t) (rounded q t)

variable {p q : ℚ}

theorem four (hp : 0 ≤ p) (hp' : p ≤ 1) (t : ℚ) : rounded p t ≤ 4 := by
  have h := (segment_ok hp hp').1
  unfold rounded
  split <;> omega

theorem ordered (hp : 0 ≤ p) (hl : p ≤ q) (hq : q ≤ 1) (t : ℚ) :
    rounded p t ≤ rounded q t := by
  rcases (segment_mono hl).eq_or_lt with he|he
  · have hh := fraction_mono hp (hl.trans hq) hl he
    unfold rounded
    split_ifs <;> first | omega | linarith
  unfold rounded
  split_ifs <;> omega

structure Layers (U : Finset ℚ) (d : ℚ → ℚ) : Prop where
  nn : ∀ t ∈ U, 0 ≤ d t
  full : ∑ t ∈ U,d t = 1
  portion : ∀ x ∈ U, (∑ t ∈ U, if t ≤ x then d t else 0) = x

variable {U : Finset ℚ} {d : ℚ → ℚ}

theorem layering (H : Finset ℚ) (h : ∀ x ∈ H,0 ≤ x ∧ x ≤ 1) :
    ∃ d, Layers (insert 1 H) d := by
  have h₁ : ∀ x ∈ insert 1 H,0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨zero_le_one,le_rfl⟩
    exact h _ hx
  obtain ⟨d,hd,he⟩ := levels_exist _ (fun _ hx => (h₁ _ hx).1)
  have ht := he 1 (mem_insert_self _ _)
  rw [sum_ite_of_true (fun t ht => (h₁ t ht).2)] at ht
  exact ⟨d,hd,ht,he⟩

theorem layer_two (h : Layers U d) (hp : p ∈ U) (hq : q ∈ U) (he : p ≤ q)
    (a b c : ℚ) :
    (∑ t ∈ U, d t * (if t ≤ p then c else if t ≤ q then b else a)) =
      (1-q)*a + (q-p)*b + p*c := by
  have step (t : ℚ) :
      d t * (if t ≤ p then c else if t ≤ q then b else a) =
        d t*a + (if t ≤ q then d t else 0)*(b-a) + (if t ≤ p then d t else 0)*(c-b) := by
    by_cases h₁ : t ≤ p
    · rw [ite_eq_left h₁,ite_eq_left (h₁.trans he),ite_eq_left h₁]
      ring
    · by_cases h₂ : t ≤ q <;> simp [h₁,h₂]
      ring
  simp only [step,sum_add_distrib,← sum_mul,h.full,h.portion _ hp,h.portion _ hq]
  ring

theorem layer_pick (h : Layers U d) (hp : fraction p ∈ U) (hq : fraction q ∈ U)
    (f : Index → ℚ) :
    (∑ t ∈ U,d t * f (pick p q t)) = ∑ j,prob p q j * f j := by
  rw [prob_sum]
  by_cases he : fraction p ≤ fraction q
  · let a := f (index (segment p) (segment q))
    let b := f (index (segment p) (segment q+1))
    let c := f (index (segment p+1) (segment q+1))
    have h₁ (t : ℚ) : f (pick p q t) =
        if t ≤ fraction p then c else if t ≤ fraction q then b else a := by
      unfold pick rounded
      split_ifs <;> first | rfl | linarith
    simp only [h₁,layer_two h hp hq he a b c]
    simp [postIndex,postW,postTri,posteriorTri,W3.avg,unitW,he,tri,a,b,c]
  · let a := f (index (segment p) (segment q))
    let b := f (index (segment p+1) (segment q))
    let c := f (index (segment p+1) (segment q+1))
    have h₁ (t : ℚ) : f (pick p q t) =
        if t ≤ fraction q then c else if t ≤ fraction p then b else a := by
      unfold pick rounded
      split_ifs <;> first | rfl | linarith
    simp only [h₁,layer_two h hq hp (le_of_not_ge he) a b c]
    simp [postIndex,postW,postTri,posteriorTri,W3.avg,unitW,he,tri,a,b,c]

end
end R65.Smooth
