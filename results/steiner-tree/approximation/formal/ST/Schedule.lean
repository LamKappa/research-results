import ST.Law

/-! A finite stationary initialization. The entire subtree below a vertex
can be sampled after its incoming step. Neither its own orientation nor
the realization of any other selected set is conditioned upon. -/
namespace ST
open Law

structure Rates where
  r : ℝ
  s : ℝ
  t : ℝ
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  t0 : 0 ≤ t
  mass : 4*r+6*s+10*t=1

namespace Rates
noncomputable def a (w : Rates) := w.r+w.s+w.t

theorem a_nonneg (w : Rates) : 0 ≤ w.a := add_nonneg (add_nonneg w.r0 w.s0) w.t0
theorem can_start (w : Rates) : 0 < 1-2*w.a := by
  unfold a; linarith [w.mass, w.s0,w.t0]

/-- The lottery for a fresh mismatch has weights proportional to
r, 2s and 4t. Its three outcomes are tags 1,2,3. -/
noncomputable def draw (w : Rates) : Law ℕ :=
  .mix (w.r/(w.r+2*w.s+4*w.t))
    (div_nonneg w.r0 (by linarith [w.r0,w.s0,w.t0]))
    ((div_le_iff₀ (by linarith [w.mass,w.s0,w.t0] : 0 < w.r+2*w.s+4*w.t)).mpr
      (by linarith [w.s0,w.t0])) (.pure 1)
    (.mix ((2*w.s)/(2*w.s+4*w.t))
      (div_nonneg (by linarith [w.s0]) (by linarith [w.s0,w.t0]))
      (by
        rcases (show 0 ≤ 2*w.s+4*w.t by linarith [w.s0,w.t0]).eq_or_lt with h | h
        · rw [← h, div_zero]; norm_num
        exact (div_le_iff₀ h).mpr (by linarith [w.t0])) (.pure 2) (.pure 3))

theorem draw_supported (w : Rates) {k} (h : k ∈ w.draw) : k = 1 ∨ k = 2 ∨ k = 3 := by
  simpa [draw] using h

theorem draw_avg (w : Rates) (f : ℕ → ℝ) :
    (1-2*w.a)/2 * w.draw.avg f = w.r*f 1+2*w.s*f 2+4*w.t*f 3 := by
  let b := 2*w.s+4*w.t
  have eq : (1-2*w.a)/2 = w.r+b := by unfold a b; linarith [w.mass]
  have pp : w.r+b ≠ 0 := ne_of_gt (by rw [←eq]; exact div_pos w.can_start (by norm_num))
  have inner : b * (2*w.s/b * f 2 + (1-2*w.s/b)*f 3) = 2*w.s*f 2+4*w.t*f 3 := by
    by_cases pos : b = 0
    · have hs : w.s = 0 := by unfold b at pos; linarith [w.s0,w.t0]
      have ht : w.t = 0 := by unfold b at pos; linarith [w.s0,w.t0]
      rw [pos, hs, ht]; ring
    have z := mul_div_cancel₀ (2*w.s) pos
    calc
      _ = 2*w.s*f 2 + (b-2*w.s)*f 3 := by
        rw [mul_add,← mul_assoc,z,← mul_assoc, mul_sub, mul_one, z]
      _ = _ := by unfold b; ring
  rw [eq]
  simp only [draw,avg]
  rw [show w.r+2*w.s+4*w.t = w.r+b by unfold b; ring,
    mul_add,← mul_assoc,mul_div_cancel₀ _ pp,←mul_assoc,mul_sub,mul_one,
    mul_div_cancel₀ _ pp,add_sub_cancel_left,inner]
  ring

end Rates

inductive Phase
  | free | no1 | no2 | two | three2 | three1
  deriving DecidableEq, Repr

structure Decision where
  phase : Phase
  chosen : ℕ
  deriving DecidableEq, Repr

namespace Phase

def idle (p : Phase) : Decision := ⟨p,0⟩
def pick (k : ℕ) : Decision := ⟨.no2,k⟩

def reset (k : ℕ) : Decision :=
  if k = 1 then pick 1 else if k = 2 then idle .two else idle .three2

def hit : Phase → Decision
  | .free => idle .free
  | .no1 => idle .free
  | .no2 => idle .no1
  | .two => pick 2
  | .three2 => idle .three1
  | .three1 => pick 3

def miss (p : Phase) (k : ℕ) : Decision :=
  match p with
  | .no1 => idle .free
  | .no2 => idle .no1
  | _ => reset k

def read (p : Phase) (b : Bool) (k : ℕ) : Decision := if b then hit p else miss p k

noncomputable def after (w : Rates) (p : Phase) (b : Bool) : Law Decision :=
  w.draw.map (p.read b)

noncomputable def advance (w : Rates) (p : Phase) : Law Decision :=
  Law.bit.bind (after w p)

noncomputable def measure (w : Rates) (f : Phase → ℝ) : ℝ :=
  2*w.a * f .free + w.a * f .no1 + w.a * f .no2 + 2*w.s * f .two +
    4*w.t * f .three2 + 2*w.t * f .three1

theorem mass (w : Rates) : measure w (fun _ => 1) = 1 := by
  unfold measure Rates.a; linarith [w.mass]

theorem advance_avg (w : Rates) (f : Decision → ℝ) (p : Phase) :
    (advance w p).avg f =
      (f (hit p) + w.draw.avg (fun k => f (miss p k)))/2 := by
  rw [advance,avg_bind,avg_bit,after,after,avg_map,avg_map]
  simp only [read,ite_true,Bool.false_eq_true,ite_false,avg_const]

theorem incoming (w : Rates) (f : Decision → ℝ) :
    measure w (fun p => (advance w p).avg f) =
      2*w.a*f (idle .free)+w.a*f (idle .no1)+2*w.s*f (idle .two)+
      4*w.t*f (idle .three2)+2*w.t*f (idle .three1)+
      w.r*f (pick 1)+w.s*f (pick 2)+w.t*f (pick 3) := by
  have h := w.draw_avg (fun k => f (reset k))
  simp only [show reset 1 = pick 1 by rfl,show reset 2 = idle .two by rfl,
    show reset 3 = idle .three2 by rfl] at h
  simp only [measure,advance_avg,hit,miss,avg_const]
  have eq : 2*w.a+2*w.s+4*w.t+2*w.t = 1-2*w.a := by
    unfold Rates.a; linarith [w.mass]
  linear_combination h + (w.draw.avg (fun k => f (reset k))/2)*eq

theorem stationary (w : Rates) (f : Phase → ℝ) :
    measure w (fun p => (advance w p).avg (fun z => f z.phase)) = measure w f := by
  rw [incoming w (fun z => f z.phase)]
  simp only [idle,pick,measure,Rates.a]; ring

theorem selected (w : Rates) (f : ℕ → ℝ) (f0 : f 0 = 0) :
    measure w (fun p => (advance w p).avg (fun z => f z.chosen)) =
      w.r*f 1 + w.s*f 2 + w.t*f 3 := by
  rw [incoming w (fun z => f z.chosen)]
  simp only [idle,pick,f0,mul_zero,zero_add,add_zero]

end Phase
end ST
