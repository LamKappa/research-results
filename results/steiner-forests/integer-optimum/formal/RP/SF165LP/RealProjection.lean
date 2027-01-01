import RP.SF165LP.Matrix
import RP.SF165LP.RealCut

/-! Original coordinates of real assignments, as distinct from the set
of objective values. No choice of an optimum is used for these claims. -/
namespace R65.Journal
noncomputable section
open R67 R67.Net R67.Matrix Finset
open scoped Classical

def realOriginal {E D : Type} (z : Key E D → ℝ) (i : E) := z (.original i)

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : R67.Front E D) (av : Finset E → ℚ) (es : List E) (n : ℕ)

theorem rational_sound (z : Values E D) (hz : holds (matrix g a av es n).rows z) :
    g.Covers ∅ (original z) ∧ ∀ i, original z i ≤ 1 := by
  obtain ⟨hu,x,hs,hx,_⟩ := (matrix_spec g a av es n (original z)).mpr ⟨z,rfl,hz⟩
  have hc := g.flow_cut hx
  refine ⟨⟨fun i => (hc.nn i).trans (hs i),?_⟩,hu⟩
  intro l hl hd
  exact (hc.cut l hl hd).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hs i) (g.cap_nn _ _))

theorem real_sound (z : Key E D → ℝ) (hz : RealHolds (matrix g a av es n).rows z) :
    CutPoint g (realOriginal z) ∧
      (matrix g a av es n).minimize.real z = ∑ i, (g.cost i:ℝ)*realOriginal z i := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    have h1 := sound_real hz (Form.var (.original i)) (b:=0) (fun y hy => by
      rw [Form.eval_var];exact (rational_sound g a av es n y hy).1.nn i)
    have h2 := sound_real hz (Form.times (-1) (Form.var (.original i))) (b:=-1) (fun y hy => by
      rw [Form.eval_times,Form.eval_var,neg_one_mul]
      exact neg_le_neg ((rational_sound g a av es n y hy).2 i))
    simpa [realOriginal,Form.real,Form.times,Form.var] using And.intro h1 h2
  · intro l hl
    have h1 := sound_real hz (Form.sum univ R67.Matrix.Id.original (g.cap l)) (b:=1)
      (fun y hy => by
        rw [Form.eval_sum]
        exact (rational_sound g a av es n y hy).1.cut l (by simp [Net.closed]) hl)
    rw [dot,Rat.cast_one] at h1
    exact h1
  rw [matrix_objective,total,dot]
  rfl

theorem real_embed {X : E → ℚ} (hx : projection g a av es n X) :
    ∃ z, realOriginal z = (fun i => (X i:ℝ)) ∧
      RealHolds (matrix g a av es n).rows z ∧
      (matrix g a av es n).minimize.real z = (g.value X:ℝ) := by
  obtain ⟨v,rfl,hv⟩ := (matrix_spec g a av es n X).mp hx
  refine ⟨fun i => v i,rfl,?_,?_⟩
  · intro r hr
    rw [Form.coerce,Form.coerce]
    exact Rat.cast_le.mpr (hv r hr)
  rw [Form.coerce,matrix_eval]

theorem real_values_subset : realCosts (matrix g a av es n) ⊆ cutBox g := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hc,he⟩ := real_sound g a av es n z hz
  exact ⟨_,hc,he.symm⟩

theorem real_nonnegative (c : ℝ) (hc : c ∈ realCosts (matrix g a av es n)) :
    0 ≤ c := by
  obtain ⟨x,hx,rfl⟩ := real_values_subset g a av es n hc
  exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast g.nn i) (hx.1 i).1

theorem real_empty (hg : ¬g.possible) :
    realCosts (matrix g a av es n) = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  intro h
  exact hg ((Solver.cut_feasible g).mp
    ((h.mono (real_values_subset g a av es n)).mono (cutBox_subset g)))

theorem real_binary (hi : ∀ H, g.serves H → projection g a av es n (paidBits H))
    (H : Finset E) :
    (∃ z, realOriginal z = (fun i => (paidBits H i:ℝ)) ∧
      RealHolds (matrix g a av es n).rows z) ↔ g.serves H := by
  constructor
  · rintro ⟨z,he,hz⟩
    apply (paid_cut_iff g H).mp
    rw [← he]
    exact (real_sound g a av es n z hz).1
  intro h
  obtain ⟨z,he,hz,_⟩ := real_embed g a av es n (hi H h)
  exact ⟨z,he,hz⟩

theorem real_feasible (hi : ∀ H, g.serves H → projection g a av es n (paidBits H)) :
    (realCosts (matrix g a av es n)).Nonempty ↔ g.possible := by
  constructor
  · exact fun h => (Solver.cut_feasible g).mp
      ((h.mono (real_values_subset g a av es n)).mono (cutBox_subset g))
  intro hg
  obtain ⟨H,hH⟩ := g.possible_iff.mp hg
  obtain ⟨z,_,hz,hv⟩ := real_embed g a av es n (hi H hH)
  exact ⟨_,z,hz,hv⟩

theorem real_bound {A : Finset E}
    (hPay : ∀ X, projection g a av es n X → g.bill A ≤ Cfg.r*g.value X)
    (z : Key E D → ℝ) (hz : RealHolds (matrix g a av es n).rows z) :
    (g.bill A:ℝ) ≤ (Cfg.r:ℝ)*(matrix g a av es n).minimize.real z := by
  have hv : (matrix g a av es n).minimize.real z ∈ realCosts (matrix g a av es n) :=
    ⟨z,hz,rfl⟩
  obtain ⟨q,hq,hu⟩ := real_reduce hv
  obtain ⟨X,hX,rfl⟩ := (matrix_cost g a av es n q).mp hq
  have hp := (Rat.cast_le (K:=ℝ)).mpr (hPay X hX)
  rw [Rat.cast_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left hu (by exact_mod_cast Cfg.r_pos.le))

end
end R65.Journal
