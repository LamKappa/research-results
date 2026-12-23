module

public import OFT.Round

/-! The parameter-free three-job lemma, before inserting the two
numerical old offers. All time and work variables are real. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Role

abbrev Service := Bool → Bool → Role → ℝ → ℝ

structure Margins (x r d z c : ℝ) : Prop where
  r_c : 1 ≤ r-c
  x_z : 1 ≤ x-z
  long_y : 1 ≤ r+d-z-c
  both_z : 1 ≤ 2*z-x-r
  dp : 0 < d
  zp : 0 < z
  cn : 0 ≤ c

def yLeft (r d : ℝ) (a : Bool) := if a then r+d else r

/-- The tests use cumulative service since Z's release. -/
structure Response (r z : ℝ) (S : Service) : Prop where
  nn : ∀ a b i t, 0 ≤ t → 0 ≤ S a b i t
  mono : ∀ a b i, Monotone (S a b i)
  cap : ∀ a b t, 0 ≤ t → S a b X t + S a b Y t + S a b Z t ≤ t
  replay : ∀ a b t, 0 ≤ t → (a = false → S true true Y t < r) →
    (b = false → S true true Z t < z) → ∀ i, S a b i t = S true true i t

def cutoff (x r z c : ℝ) (a b : Bool) :=
  if a then c + zSize z b else if b then x+r else z

def LeftAt (x r d z : ℝ) (S : Service) (a b : Bool) (t : ℝ) :=
  1/2 ≤ x - S a b X t ∧ 1/2 ≤ yLeft r d a - S a b Y t ∧
  1/2 ≤ zSize z b - S a b Z t

namespace Margins
variable {x r d z c : ℝ} {S : Service} (m : Margins x r d z c)
include m

theorem zr : r+2 ≤ z := by linarith [m.x_z,m.both_z]
theorem zw : z < x+r := by linarith [m.x_z,m.r_c,m.cn]
theorem wz : x+r < 2*z := by linarith [m.both_z]

theorem bounds (a b : Bool) : 0 < cutoff x r z c a b ∧ cutoff x r z c a b ≤ 2*z+c := by
  cases a <;> cases b <;> simp only [cutoff,zSize,Bool.false_eq_true,ite_true,ite_false] <;>
    constructor <;> linarith [m.zp,m.cn,m.zw,m.wz]

theorem first (h : Response r z S) (hu : r-1/2 ≤ S true true Y z) :
    LeftAt x r d z S true false (c+z) := by
  have hz : S true true Z z < z := by
    linarith [h.nn true true X z m.zp.le,h.cap true true z m.zp.le,m.r_c,m.cn]
  have he := h.replay true false z m.zp.le (by simp) (fun _ => hz) Y
  have hg := h.mono true false Y (show z ≤ c+z by linarith [m.cn])
  have ht := add_nonneg m.cn m.zp.le
  have hf := h.cap true false _ ht
  have h1 := h.nn true false X _ ht
  have h2 := h.nn true false Z _ ht
  simp only [LeftAt,yLeft,zSize,ite_true,Bool.false_eq_true,ite_false]
  exact ⟨by linarith [m.x_z,m.r_c],by linarith [m.long_y],by linarith [m.r_c]⟩

theorem second (h : Response r z S) (hu : S true true Y z < r-1/2)
    (hv : S true true Z z < z-1/2) : LeftAt x r d z S false false z := by
  have he := h.replay false false z m.zp.le (fun _ => by linarith) (fun _ => by linarith)
  have h1 := h.nn true true Y _ m.zp.le
  have h2 := h.nn true true Z _ m.zp.le
  have h3 := h.cap true true _ m.zp.le
  simp only [LeftAt,yLeft,zSize,Bool.false_eq_true,ite_false,he]
  exact ⟨by linarith [m.x_z],by linarith,by linarith⟩

theorem third (h : Response r z S) (hv : z-1/2 ≤ S true true Z z)
    (hw : S true true Y (x+r) < r-1/2) : LeftAt x r d z S false true (x+r) := by
  have ht := (m.zp.trans m.zw).le
  have he := h.replay false true _ ht (fun _ => by linarith) (by simp)
  have hz := h.mono true true Z m.zw.le
  have h1 := h.nn true true X _ ht
  have h2 := h.nn true true Y _ ht
  have hc := h.cap true true _ ht
  simp only [LeftAt,yLeft,zSize,Bool.false_eq_true,ite_false,ite_true,he]
  exact ⟨by linarith [m.zr],by linarith,by linarith [m.both_z]⟩

theorem fourth (h : Response r z S) (hv : z-1/2 ≤ S true true Z z)
    (hu : r-1/2 ≤ S true true Y (x+r)) : LeftAt x r d z S true true (c+2*z) := by
  have ht : 0 ≤ c+2*z := by linarith [m.cn,m.zp]
  have hy := h.mono true true Y (show x+r ≤ c+2*z by linarith [m.wz,m.cn])
  have hz := h.mono true true Z (show z ≤ c+2*z by linarith [m.zp,m.cn])
  have hc := h.cap true true _ ht
  have h1 := h.nn true true X _ ht
  simp only [LeftAt,yLeft,zSize,ite_true]
  exact ⟨by linarith [m.x_z,m.r_c],by linarith [m.long_y],by linarith [m.r_c]⟩

theorem choose (h : Response r z S) :
    ∃ a b : Bool, LeftAt x r d z S a b (cutoff x r z c a b) := by
  rcases le_or_gt (r-1/2) (S true true Y z) with hu|hu
  · exact ⟨true,false,m.first h hu⟩
  rcases lt_or_ge (S true true Z z) (z-1/2) with hz|hz
  · exact ⟨false,false,m.second h hu hz⟩
  rcases lt_or_ge (S true true Y (x+r)) (r-1/2) with hw|hw
  · exact ⟨false,true,m.third h hz hw⟩
  · exact ⟨true,true,m.fourth h hz hw⟩

end Margins
end OFT.Pair
