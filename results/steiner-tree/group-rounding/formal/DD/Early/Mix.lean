import DD.Early.Trigger
/-! One joint calculation for ordinary pressure and the overlap payment
in (19). The comparison between actual and independent marginals is
applied to the whole convex expression, with a possible decreasing part. -/
namespace DD.Early
open KSum Finset Price Clock Budget
noncomputable section

theorem rise_kink {l B v : ℝ} (hl : 0 ≤ l) (b : 0 ≤ B) (d k : ℝ) :
    kink d k l v + p l * max 0 (B - max 0 (d-v)) ≤ kink d k l (v+B) := by
  have a := p_pos l
  have h := q_pos hl
  have m1 : max 0 (v-d)+max 0 (B-max 0 (d-v)) ≤ max 0 (v+B-d) := by
    simp only [max_def];split_ifs <;> linarith
  have m2 : max 0 (v-k) ≤ max 0 (v+B-k) := max_le_max le_rfl (by linarith)
  unfold kink
  linarith [mul_le_mul_of_nonneg_left m1 a.le,mul_le_mul_of_nonneg_left m2 h]

namespace Site
variable {V ι : Type} (c : Site V)
def di := max 0 (c.d-c.v')
def dj := max 0 (c.d-c.u)
def curve (l σ x : ℝ) :=
  q l^2*kink c.d c.k l x + σ*p l^2*q l*max 0 (c.d-x)

theorem increases {l σ : ℝ} (hl : 0 ≤ l) (z : 0 ≤ σ) :
    IncreasingDifferences (c.curve l σ) :=
  ((curved _ _ hl).times (sq_nonneg _)).plus
    ((IncreasingDifferences.shortage _).times
      (mul_nonneg (mul_nonneg z (sq_nonneg _)) (q_pos hl)))

theorem overlap (A B : ℝ) :
    c.o - max 0 (A-c.di) - max 0 (B-c.dj) ≤ max 0 (c.d-(A+B)) := by
  have xu : c.di = c.d-min c.v' c.d := slack_diff _ _
  have xv : c.dj = c.d-min c.u c.d := slack_diff _ _
  unfold o
  linarith [le_max_right 0 (A-c.di),le_max_right 0 (B-c.dj),le_max_right 0 (c.d-(A+B))]

variable [DecidableEq V]

def mixed (l σ : ℝ) (S T : Finset V) :=
    q l^2*(hit c.i S * hit c.j T * kink c.d c.k l (c.u+c.v') +
      hit c.i S * nohit c.j T * kink c.d c.k l c.u +
      nohit c.i S * hit c.j T * kink c.d c.k l c.v') +
    p l*q l^2*(inactive c.i c.a c.di S * hit c.j T +
      hit c.i S * inactive c.j c.b c.dj T) +
    σ*p l^2*q l*(nohit c.i S*nohit c.j T*c.o -
      inactive c.i c.a c.di S*nohit c.j T - nohit c.i S*inactive c.j c.b c.dj T)

def flow (A : World V ι) (l : ℝ) :=
  A.mean l (inactive c.i c.a c.di) + A.mean l (inactive c.j c.b c.dj)

variable {c} {A : World V ι}
set_option maxHeartbeats 850000 in
theorem OK.mix (h : c.OK A) {l σ : ℝ} (hl : 0 ≤ l) (z : 0 ≤ σ) (S T : Finset V) :
    c.mixed l σ S T ≤ c.curve l σ (Y c.i c.a S+Y c.j c.b T) := by
  let P := reduced c.i c.a S
  let Q := reduced c.j c.b T
  have nonneg : 0 ≤ σ*p l^2*q l := mul_nonneg (mul_nonneg z (sq_nonneg _)) (q_pos hl)
  have ri := h.part.left
  have rj := h.part.right
  have ai := h.part.legal.2.1
  have aj := h.part.legal.2.2.2
  have pay (t) : q l^2*kink c.d c.k l t ≤ c.curve l σ t :=
    le_add_of_nonneg_right (mul_nonneg nonneg (le_max_left ..))
  rcases hit_values c.i S with i|i <;> rcases hit_values c.j T with j|j
  · have h0 : 0 ≤ kink c.d c.k l (P+Q) :=
      add_nonneg (mul_nonneg (p_pos l).le (le_max_left ..))
        (mul_nonneg (q_pos hl) (le_max_left ..))
    rw [low_branch ri ai S i,low_branch rj aj T j]
    simp only [mixed,inactive,nohit,i,j,sub_zero,zero_mul,mul_zero,mul_one,one_mul,add_zero,zero_add]
    exact (mul_le_mul_of_nonneg_left (c.overlap P Q) nonneg).trans
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg (q l)) h0))
  · rw [low_branch ri ai S i,clipped rj aj T j]
    apply le_trans _ (pay _)
    change _ ≤ q l^2 * kink c.d c.k l (P+c.v')
    have step := mul_le_mul_of_nonneg_left
      (rise_kink (v:=c.v') hl (reduced_nn c.i c.a S) c.d c.k) (sq_nonneg (q l))
    simp only [mixed,inactive,nohit,i,j,sub_zero,sub_self,zero_mul,mul_zero,mul_one,
      one_mul,add_zero,zero_add,usable,di]
    dsimp only [P]
    rw [add_comm (reduced ..)]
    linarith
  · rw [clipped ri ai S i,low_branch rj aj T j]
    apply le_trans _ (pay _)
    change _ ≤ q l^2 * kink c.d c.k l (c.u+Q)
    have step := mul_le_mul_of_nonneg_left
      (rise_kink (v:=c.u) hl (reduced_nn c.j c.b T) c.d c.k) (sq_nonneg (q l))
    simp only [mixed,inactive,nohit,i,j,sub_zero,sub_self,zero_mul,mul_zero,mul_one,
      one_mul,add_zero,zero_add,usable,dj]
    dsimp only [Q]
    linarith
  · rw [clipped ri ai S i,clipped rj aj T j]
    apply le_trans _ (pay _)
    simp [mixed,inactive,nohit,i,j,u,v']

end Site
end
end DD.Early
