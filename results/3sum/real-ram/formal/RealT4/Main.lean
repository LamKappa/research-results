import RealT4.Drive

/-!
Four public endpoints with concrete memory reads, a bit cursor, and output
serialization. Sizes are natural parameters. The same program works at every
size and on every allowed input, without hypotheses on the real values.
-/
noncomputable section
namespace RealT4.Fresh
open RealT4.Board RealT4.Machine RealT4.Schedule RealT4.Probability RealT4.EndToEnd

variable {X : Type} [Fmt X]
def worstOnStream (p : RandomProgram X) (spec : X → List Answer → Prop)
    (w n : ℕ) (x : X) (r : Stream) :=
  let u := drive p n x r
  u.flips=Flip.draws n ∧ u.flips ≤ u.cost ∧ u.cost ≤ wordCap n w ∧
    outputOK w n u.store ∧ spec x (output p n x r)

/-- Prefix equality fixes the entire outcome, including all charges. -/
theorem same_run (p : RandomProgram X) (n : ℕ) (x : X) (r s : Stream)
    (h : ∀ i < Flip.draws n, r i=s i) :
    drive p n x r=drive p n x s := by
  have he : fill n x r=fill n x s := by
    rw [fill_eq,fill_eq,Flip.prefix_only h]
  unfold drive
  rw [he]

def bound (p : RandomProgram X) (allowed : ℕ → X → Prop)
    (spec : X → List Answer → Prop) : Prop :=
  ∃ w b : ℕ, ∀ n x, allowed n x →
    headerSafe n w ∧
    (∀ r, worstOnStream p spec w n x r) ∧
    (∀ r s : Stream, (∀ i < Flip.draws n, r i=s i) → drive p n x r=drive p n x s) ∧
    (Flip.space n).Nodup ∧ (Flip.space n).length=2^Flip.draws n ∧
    (∀ z, z ∈ Flip.space n ↔ z.length=Flip.draws n) ∧
    (total (Flip.space n) (fun z => (drive p n x (replay z)).cost))^2 ≤
      (2^Flip.draws n)^2 * (n+1)^3 * slack n^b

theorem paid (p : RandomProgram X) (n : ℕ) (x : X) (r : Stream) :
    (drive p n x r).flips ≤ (drive p n x r).cost := by
  have e := (drive_eq p n x r).2.1
  have he : (fill n x r).overhead=(4*heightOut n+4)*countOut n+1 := by rw [fill_eq]
  have h : Flip.draws n ≤ (fill n x r).overhead := by
    rw [he,Flip.draws];nlinarith
  change _ ≤ (header n).cost+(fill n x r).overhead+(drive p n x r).store.cost+
    (Print.answers (drive p n x r).store).cost
  omega

theorem transfer {p : RandomProgram X} {allowed : ℕ → X → Prop}
    {spec : X → List Answer → Prop} (v : LasVegas p allowed spec) : bound p allowed spec := by
  obtain ⟨w,b,h⟩ := v
  refine ⟨w,b,?_⟩
  intro n x hx
  obtain ⟨hs,hr,hm,hnd,hsize,_,ht⟩ := h n x hx
  refine ⟨hs,?_,?_,hnd,hsize,hm,?_⟩
  · intro r
    obtain ⟨hdata,hout,_,hh⟩ := hr r
    obtain ⟨ho,hf,hc⟩ := drive_eq p n x r
    refine ⟨hf,paid _ _ _ _,hc.trans hh,?_,?_⟩
    · rw [ho];exact hout
    · unfold output;rw [ho];exact hdata
  · intro r s he
    exact same_run p n x r s he
  · apply le_trans _ ht
    apply Nat.pow_le_pow_left
    apply total_le
    intro y hy
    have e := (drive_eq p n x (replay y)).2.2
    rwa [supply_replay hy] at e

end RealT4.Fresh

namespace RealT4

/-- Real 3SUM, all targets. Fair bits, correct return for every stream.
The exponent in the squared expectation is three. -/
theorem real_three_sum_las_vegas :
    Fresh.bound Random.program Within Correct :=
  Fresh.transfer threeRandomized

/-- Zero sum at three distinct original indices, per third index. -/
theorem real_three_sum_single_las_vegas :
    Fresh.bound Random.singleProgram Single DistinctCorrect :=
  Fresh.transfer singleRandomized

/-- Real 3SUM, all targets. No random input.
The exponent in the cubed worst-case time is five. -/
theorem real_three_sum_deterministic :
    EndToEnd.WorstCase (Schedule.init Det.program) Within Correct :=
  threeDeterministic

/-- The deterministic one-list algorithm returns one result per third index. -/
theorem real_three_sum_single_deterministic :
    EndToEnd.WorstCase (Schedule.init Det.singleProgram) Single DistinctCorrect :=
  singleDeterministic

end RealT4
