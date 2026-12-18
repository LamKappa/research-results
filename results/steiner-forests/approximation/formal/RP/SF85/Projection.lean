import RP.SF85.Minimum

namespace R85.Matrix
open Finset
noncomputable section
variable {E D X : Type}

theorem sound_real {R : Rows (Id E D)} {x : Id E D → ℝ} (hx : RealHolds R x)
    (f : Form (Id E D)) {b : ℚ} (h : ∀ y, holds R y → b ≤ f.eval y) :
    (b:ℝ) ≤ f.real x := by
  let M : Problem E D := ⟨f,R⟩
  obtain ⟨_,⟨v,hv,rfl⟩,hp⟩ :=
    real_reduce (M:=M) (c:=f.real x) (show f.real x ∈ realCosts M from ⟨x,hx,rfl⟩)
  exact (Rat.cast_le.mpr (h _ hv)).trans hp

theorem dot {I : Type} [QCode I] (S : Finset I) (v : I → X) (c : I → ℚ) (x : X → ℝ) :
    (Form.sum S v c).real x = ∑ i ∈ S, (c i:ℝ) * x (v i) := by
  simp [Form.real,Form.sum,Function.comp_def]
end
end R85.Matrix

namespace R85.Solver
open Finset R85.Matrix
noncomputable section
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D] [DecidableEq V] [DecidableEq E]
    [DecidableEq D] [QCode V] [QCode E] [QCode D] (g : Net V E D)

omit [DecidableEq D] in
private theorem at_root (a : Front E D) (es : List E) (n : ℕ) (P : Finset E) (z : Values E D)
    (h : holds (subtree g a es n P) z) : g.Supports P (edges z) := by
  have hs : holds (supports g P) z := by
    cases n with
    | zero => exact h
    | succ n => rw [subtree] at h;exact ((both _ _ _).mp h).1
  exact (valid_equiv g).mpr ⟨_,(supports_eq g).mp hs⟩

theorem originals (z : Values E D) (hz : holds (program g).rows z) :
    g.Covers g.free (original z) ∧ ∀ i, original z i ≤ 1 := by
  have hw : holds (root E D) z ∧ g.Supports g.free (edges z) := by
    rw [program] at hz
    have he (h : holds (initialRows g).rows z) :
        holds (root E D) z ∧ g.Supports g.free (edges z) := by
      obtain ⟨h1,h2⟩ := (both _ _ _).mp h
      exact ⟨h1,(valid_equiv g).mpr ⟨_,(supports_eq g).mp h2⟩⟩
    split at hz
    · split at hz
      · exact he hz
      obtain ⟨h1,h2⟩ := (both _ _ _).mp hz
      exact ⟨h1,at_root g _ _ _ _ _ h2⟩
    exact he hz
  obtain ⟨hu,hm⟩ := root_eq.mp hw.1
  have h := g.flow_cut hw.2
  refine ⟨⟨fun i => (h.nn i).trans (hm i),?_⟩,hu⟩
  intro l hl hd
  exact (h.cut l hl hd).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hm i) (g.cap_nn _ _))

def filled (z : Matrix.Id E D → ℝ) (i : E) : ℝ :=
  if i ∈ g.free then 1 else z (.original i)

theorem proj_real {z : Matrix.Id E D → ℝ} (h : RealHolds (program g).rows z) :
    (∀ i, 0 ≤ z (.original i) ∧ z (.original i) ≤ 1) ∧
    (∀ i, 0 ≤ filled g z i ∧ filled g z i ≤ 1) ∧
    (∀ l : V → Bit, g.sig l ≠ 0 → 1 ≤ ∑ i, (g.cap l i:ℝ)*filled g z i) ∧
    (program g).minimize.real z = ∑ i, (g.cost i:ℝ)*filled g z i := by
  have he (i : E) : 0 ≤ z (.original i) ∧ z (.original i) ≤ 1 := by
    have h1 := sound_real h (Form.var (.original i)) (b:=0) (fun y hy => by
      rw [Form.eval_var];exact (originals g y hy).1.nn i)
    have h2 := sound_real h (Form.times (-1) (Form.var (.original i))) (b:=-1) (fun y hy => by
      rw [Form.eval_times,Form.eval_var,neg_one_mul];exact neg_le_neg ((originals g y hy).2 i))
    simpa [Form.real,Form.times,Form.var] using And.intro h1 h2
  have hn (i) : 0 ≤ filled g z i ∧ filled g z i ≤ 1 := by
    unfold filled
    split
    · norm_num
    exact he i
  refine ⟨he,hn,?_,?_⟩
  · intro l hd
    by_cases hl : g.closed g.free l
    · have h1 := sound_real h (Form.sum univ Matrix.Id.original (g.cap l)) (b:=1)
        (fun y hy => by rw [Form.eval_sum];exact (originals g y hy).1.cut l hl hd)
      rw [dot,Rat.cast_one] at h1
      apply h1.trans
      apply sum_le_sum
      intro i _
      unfold filled
      split
      · exact mul_le_mul_of_nonneg_left (he i).2 (by exact_mod_cast g.cap_nn l i)
      exact le_rfl
    obtain ⟨i,hi,hj⟩ := g.witness_cross hl
    have ha : 1 = (g.cap l i:ℝ) * filled g z i := by simp [Net.cap,hj,filled,hi]
    exact ha.trans_le (single_le_sum (f:=fun i => (g.cap l i:ℝ)*filled g z i)
      (fun i _ => mul_nonneg (by exact_mod_cast g.cap_nn l i) (hn i).1) (mem_univ _))
  have hm : (program g).minimize = total g Matrix.Id.original := by
    rw [program];split
    · split <;> rfl
    rfl
  rw [hm,total,dot]
  apply sum_congr rfl
  intro i _
  unfold filled
  split
  · next hi => simp [(g.in_free _).mp hi]
  rfl

end
end R85.Solver

