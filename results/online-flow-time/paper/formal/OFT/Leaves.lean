module

public import OFT.Three

/-! Specialization of the real three-job argument to Table 1. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Role Test

structure Trial (p : Test) (v : ℝ) (S : Service) : Prop where
  margin : p.Margin v
  nn : ∀ a b i t, 0 ≤ t → 0 ≤ S a b i t
  mono : ∀ a b i, Monotone (S a b i)
  cap : ∀ a b t, 0 ≤ t → S a b X t + S a b Y t + S a b Z t ≤ t
  replay : ∀ a b t, 0 ≤ t → (a = false → S true true Y t < r v) →
    (b = false → S true true Z t < p.z) → ∀ i, S a b i t = S true true i t

namespace Trial
variable {p : Test} {v : ℝ} {S : Service}

def Win (p : Test) (v : ℝ) (S : Service) (a b : Bool) (t : ℝ) :=
  1/2 ≤ p.x v - S a b X t ∧ 1/2 ≤ Ysize a - v - S a b Y t ∧
  1/2 ≤ zSize p.z b - S a b Z t

theorem L4 (h : Trial p v S) :
    ∃ a b : Bool, Win p v S a b (Round.span ⟨p,a,b⟩) := by
  have m : Margins (p.x v) (r v) 80 p.z p.c :=
    ⟨h.margin.r_c,h.margin.x_z,h.margin.long_y,h.margin.both_z,by norm_num,p.zp,p.nc.nn⟩
  obtain ⟨a,b,hw⟩ := m.choose (S:=S) ⟨h.nn,h.mono,h.cap,h.replay⟩
  have hW : p.x v + r v = p.W := by unfold x r W; ring
  have he : yLeft (r v) 80 a = Ysize a - v := by
    cases a <;> simp [yLeft,Ysize,r];ring
  rw [LeftAt,he,cutoff,hW] at hw
  exact ⟨a,b,hw⟩

end Trial
end OFT.Pair
