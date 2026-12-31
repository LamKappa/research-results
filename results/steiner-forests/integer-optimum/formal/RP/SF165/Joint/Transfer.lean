import RP.SF165.Joint.Common
import RP.SF165.Joint.Budget

namespace R65.Smooth
noncomputable section
open R67 R67.Closure Finset Rate
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] [QCode X]
  {i j : X} {k : Index}

namespace Market
variable {m : Market X} {A : Atlas} {z : Response X} {w : Key X → ℚ}
    {B : Finset (Key X)}


def role (B : Finset (Key X)) (i : X) (v : Action) :=
  if (i,false) ∈ B then v.K else if (i,true) ∈ B then v.N else v.D

omit [QCode X] [Fintype X] in
theorem actual (hB : Closed m.chain B) (hm : m.OK) (A : Atlas) (z : Response X) (i : X) :
    m.mix A z i (role B i) = m.voteCost A z (see B) i := by
  unfold voteCost mix mean
  apply sum_congr rfl
  intro k _
  by_cases hl : (i,false) ∈ B
  · have hu : (i,true) ∈ B := hB _ hl _ ⟨rfl,rfl,hm.1 i⟩
    simp [see,role,hl,hu]
  by_cases hu : (i,true) ∈ B <;> simp [see,role,hl,hu]

theorem simultaneous (hm : m.OK) (A : Atlas) (f : X → Index → ℚ) {b : ℚ}
    (hg : ∀ z,m.Sound z → (∑ i,f i (z i)) ≤ b) :
    (∑ i,mean (m.reply A) i (f i)) ≤ b := by
  simp only [combine]
  rw [← avg_sum (F:=univ) (fun j i => mean (m.daily A j) i (f i))]
  exact le_trans (avg_le (fun t _ => common hm _ f hg)) (const_avg length_pos b).le

theorem settle (hm : m.OK) (A : Atlas) (hB : Closed m.chain B)
    (f : X → Index → ℚ) {b : ℚ}
    (hg : ∀ z,m.Sound z →
      (∑ i,(f i (z i) + m.y i * role B i (m.act A i (z i)))) ≤ b) :
    (∑ i,mean (m.reply A) i (f i)) ≤ b + (Cfg.σ + 2*penalty)*total m.y := by
  let u i k := f i k + m.y i * role B i (m.act A i k)
  have h := simultaneous hm A u hg
  have he (i : X) :
      mean (m.reply A) i (u i) =
        mean (m.reply A) i (f i) + m.y i * m.voteCost A (m.reply A) (see B) i := by
    rw [← actual hB hm]
    unfold mix mean u
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [he,sum_add_distrib] at h
  have hp := paid hm A hB
  unfold due at hp
  linarith only [h,hp]

theorem shifted (hm : m.OK) (A : Atlas) (hB : Closed m.chain B)
    (k : X → ℚ) {b : ℚ}
    (hg : ∀ z,m.Sound z →
      (∑ i,(k i*(m.act A i (z i)).v + m.y i * role B i (m.act A i (z i)))) ≤ b) :
    (∑ i,k i*m.mix A (m.reply A) i (fun a => a.v)) ≤ b + (Cfg.σ + 2*penalty)*total m.y := by
  apply le_trans _ (settle hm A hB (fun i j => k i * (m.act A i j).v) hg)
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  unfold mix mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem bounded (hm : m.OK) (A : Atlas) (i : X) :
    0 ≤ m.mix A (m.reply A) i (fun a => a.v) ∧
      m.mix A (m.reply A) i (fun a => a.v) ≤ Cfg.vmax := by
  apply weigh (legal hm A)
  intro k
  have h := (A.profile (hm.2.2 i) (m.miss i)).range k
  exact ⟨h.1,h.2.1⟩

theorem zero (hm : m.OK) (A : Atlas) (i : X) (he : m.s i = Cfg.R) :
    m.mix A (m.reply A) i (fun a => a.v) = 0 := by
  unfold mix mean
  exact sum_eq_zero fun k _ => mul_eq_zero_of_right _ (A.action_cap (hm.2.2 i) k he)

end Market
end
end R65.Smooth
