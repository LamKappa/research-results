import RP.SF165.Joint.Tally

namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset Rate
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {i j : X} {k : Index}

namespace Market
variable {m : Market X} {A : Atlas} {z : Response X} {w : Key X → ℚ}
    {B : Finset (Key X)}

/-- Value at all cuts, also valid at a fractional posterior. -/
def due (m : Market X) (A : Atlas) (z : Response X) (u : Key X → ℚ) :=
  ∑ i,m.y i * m.voteCost A z u i

omit [DecidableEq X] [QCode X] in
theorem split (m : Market X) (A : Atlas) (z : Response X) (u : Key X → ℚ) :
    m.due A z u = m.backing A z -
      (∑ x, m.mass x * m.deviation A z x * u x) := by
  unfold due backing
  rw [Fintype.sum_prod_type,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [difference,Fintype.sum_bool]
  simp only [mass,deviation,Bool.false_eq_true,ite_false,ite_true]
  ring

omit [QCode X] in
theorem atCut (m : Market X) (A : Atlas) (z : Response X) (B : Finset (Key X)) :
    m.due A z (see B) = m.backing A z - load m.mass (m.deviation A z) B := by
  rw [split,load,by_cell (fun x => m.mass x * m.deviation A z x) B]

theorem slice (m : Market X) (A : Atlas) (w : Key X → ℚ) :
    m.due A (m.answer w) (m.belief w) = m.backing A (m.answer w) -
      cost m.chain m.mass w (m.stepD A w) :=
  split ..

theorem local_due (hm : m.OK) (A : Atlas) (w : Key X → ℚ) :
    -Cfg.σ * total m.y ≤ m.due A (m.answer w) (m.belief w) := by
  unfold total due
  rw [mul_comm,sum_mul]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (daily_bound hm _ _ _) (hm.2.1 _)

theorem combine (m : Market X) (A : Atlas) (i : X) (b : Index → ℚ) :
    mean (m.reply A) i b = avg length (fun j => mean (m.daily A j) i b) := by
  unfold mean reply
  rw [avg_sum]
  apply sum_congr rfl
  intro k _
  unfold avg
  rw [← sum_mul]
  ring

theorem avg_due (m : Market X) (A : Atlas) (u : Key X → ℚ) :
    m.due A (m.reply A) u = avg length (fun j => m.due A (m.daily A j) u) := by
  unfold due
  rw [avg_sum]
  apply sum_congr rfl
  intro i _
  rw [avg_mul]
  apply congrArg (m.y i * ·)
  unfold voteCost mix
  exact combine m A i _

theorem paid (hm : m.OK) (A : Atlas) (hB : Closed m.chain B) :
    -(Cfg.σ + 2*penalty)*total m.y ≤ m.due A (m.reply A) (see B) := by
  let d := fun j => m.due A (m.daily A j) (m.belief (m.book A j))
  have h₁ : -Cfg.σ * total m.y ≤ avg length d := by
    exact (const_avg length_pos _).symm.trans_le (avg_le fun _ _ => local_due hm _ _)
  have h₂ := regret (fun x => hm.2.1 x.1) (path hm A) hB (y:=m.mass)
  have he (j : ℕ) : load m.mass (m.stepD A (m.book A j)) B -
      cost m.chain m.mass (m.book A j) (m.stepD A (m.book A j)) =
      d j - m.due A (m.daily A j) (see B) := by
    unfold d daily
    rw [slice,atCut]
    unfold stepD
    ring
  simp only [he,avg_sub,← avg_due,weight] at h₂
  linarith only [h₁,h₂]

end Market
end
end R65.Smooth
