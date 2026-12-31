import BOne.BendTransform

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! The measure with density Z and one extra copy of [U,T].
Its expected squared coordinate is strictly between 0 and T²,
including when U is either endpoint. -/
variable {d p q k t T U a b x y ε : ℝ}

structure Window (p q T U : ℝ) : Prop where
  hp : 0 < p
  ht : 0 < T
  top : T ≤ 1
  lo : 0 ≤ U
  hi : U ≤ T
  strict : |q| * T^2 < p

theorem Window.Tspan (w : Window p q T U) : Span T := ⟨w.ht.le,w.top⟩
theorem Window.Uspan (w : Window p q T U) : Span U := ⟨w.lo,w.hi.trans w.top⟩

def combo (T U : ℝ) (f : ℝ → ℝ) := 2*(∫ t in (0:ℝ)..T, f t)-(∫ t in (0:ℝ)..U,f t)
theorem combo_def (F : Fn) (v : Quad) (T U : ℝ) :
    both F v T U=combo T U (slice F v) := rfl

theorem combo_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) (hU : U ∈ Icc (0:ℝ) T) :
    combo T U (fun t => f t-g t)=combo T U f-combo T U g := by
  have hs : uIcc (0:ℝ) U ⊆ uIcc 0 T := by
    rw [uIcc_of_le hU.1,uIcc_of_le (hU.1.trans hU.2)]
    exact Icc_subset_Icc le_rfl hU.2
  rw [combo,combo,combo,intervalIntegral.integral_sub hf hg,
    intervalIntegral.integral_sub (hf.mono_set hs) (hg.mono_set hs)]
  ring

theorem combo_mul (T U c : ℝ) (f : ℝ → ℝ) :
    combo T U (fun t => c*f t)=c*combo T U f := by
  simp only [combo,intervalIntegral.integral_const_mul]
  ring

theorem combo_pos {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T)
    (ht : 0 < T) (hu : U ∈ Icc (0:ℝ) T) (h : ∀ t ∈ Ioo (0:ℝ) T, 0 < f t) :
    0 < combo T U f := by
  have h1 := intervalIntegral.intervalIntegral_pos_of_pos_on hf h ht
  have h2 : IntervalIntegrable f volume 0 U := by
    apply hf.mono_set
    rw [uIcc_of_le hu.1,uIcc_of_le ht.le]
    exact Icc_subset_Icc le_rfl hu.2
  have h3 := h2.symm.trans hf
  have h4 : 0 ≤ ∫ t in U..T, f t := by
    rcases hu.2.eq_or_lt with e|e
    · rw [e];simp
    exact (intervalIntegral.intervalIntegral_pos_of_pos_on h3
      (fun t hm => h t ⟨hu.1.trans_lt hm.1,hm.2⟩) e).le
  rw [combo]
  linarith only [h1,h4,intervalIntegral.integral_add_adjacent_intervals h2 h3]

def weight (d p q T U : ℝ) := both mass (d,p,q,0) T U
def sumSq (d p q T U : ℝ) := both moment (d,p,q,0) T U
def mean (d p q T U : ℝ) := sumSq d p q T U / weight d p q T U

theorem int_Z (hp : 0 < p) (hT : Span T) (d q : ℝ) :
    IntervalIntegrable (Z d p q) volume 0 T :=
  good_mass.int (v:=(d,p,q,0)) hp root hT
theorem int_moment (hp : 0 < p) (hT : Span T) (d q : ℝ) :
    IntervalIntegrable (fun t => Z d p q t*t^2) volume 0 T :=
  good_moment.int (v:=(d,p,q,0)) hp root hT

variable (w : Window p q T U) (d : ℝ)
include w

theorem Window.weight : 0 < Bend.weight d p q T U :=
  combo_pos (int_Z w.hp w.Tspan d q) w.ht ⟨w.lo,w.hi⟩ (fun _ ht => Zpos ht.1 ..)

theorem Window.low : 0 < mean d p q T U := div_pos
  (combo_pos (int_moment w.hp w.Tspan d q) w.ht ⟨w.lo,w.hi⟩
    (fun _ ht => mul_pos (Zpos ht.1 ..) (pow_pos ht.1 2))) (w.weight d)

theorem Window.high : mean d p q T U < T^2 := by
  have hm := (int_Z w.hp w.Tspan d q).const_mul (T^2)
  have hz := int_moment w.hp w.Tspan d q
  have h := combo_pos (U:=U) (hm.sub hz) w.ht ⟨w.lo,w.hi⟩ (fun _ ht => by
    rw [mul_comm]
    exact sub_pos.mpr (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ ht.2 ht.1.le (by decide : 2 ≠ 0)) (Zpos ht.1 ..)))
  change 0 < combo T U (fun t => T^2*Z d p q t - Z d p q t*t^2) at h
  rw [combo_sub hm hz ⟨w.lo,w.hi⟩,combo_mul] at h
  exact (div_lt_iff₀ (w.weight d)).mpr (sub_pos.mp h)

end BOne.Bend
