import Candidate.Offline2087.Profiles
namespace Offline2087.Price
open Offline2087.Tail (g p q)

/-- Equation (2). The last window also credits the first coordinate. -/
def takeFactor (k j : Nat) (v : Rat) := if k ≤ j then 1-v else 1
def residual (k : Nat) (X : Vector3) :=
  takeFactor k 0 (q*X 0) * takeFactor k 1 (q*X 1) * takeFactor k 2 (q*X 2+p*X 0)
def changeCap := (3*q+p)/30

structure Up (e : Law) (f : Sample) (val w : Rat) : Prop where
  bias : val ≤ e.mean f
  pos : 0 ≤ val
  inc : Rising f
  unit : UnitRange f
  width : Spread f w

namespace Up
variable {e : Law} {f h : Sample} {x y u v : Rat}

theorem fromHit (a : Signal e f x u) (bound : ∀ s, f s ≤ 1) (w : 0 ≤ u) (k j : Nat) :
    Up e (fun s => takeFactor k j (f s)) (takeFactor k j x) u := by
  by_cases b : k ≤ j
  · simp only [takeFactor,ite_eq_left b]
    have x₁ := e.hi bound
    rw [a.identity] at x₁
    exact ⟨by rw [e.sub,e.const,a.identity];exact Rat.le_refl,
      by grind, fun s t v => by have := a.falls s t v;grind,
      fun s => by have := a.nn s;have := bound s;grind, a.width.neg 1⟩
  · simp only [takeFactor,ite_eq_right b]
    exact ⟨by rw [e.const];exact Rat.le_refl,by grind,fun _ _ _ => Rat.le_refl,
      fun _ => by grind,(Spread.constant _).le w⟩

theorem mul (a : Up e f x u) (b : Up e h y v) : Up e (fun s => f s*h s) (x*y) (u+v) := by
  have nn := e.lo (f:=f) (fun s => (a.unit s).1)
  have bias := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a.bias b.pos)
    (Rat.mul_le_mul_of_nonneg_left b.bias nn)
  refine ⟨Rat.le_trans bias (e.alike _ _ ?_),Rat.mul_nonneg a.pos b.pos,?_,
    a.unit.mul b.unit,a.width.mul b.width a.unit b.unit⟩
  · intro s t
    by_cases l : clamp t ≤ clamp s
    · have := a.inc s t l;have := b.inc s t l;exact Rat.mul_nonneg (by grind) (by grind)
    · have := a.inc t s (by grind);have := b.inc t s (by grind)
      have d := Rat.mul_nonneg (show 0 ≤ f t-f s by grind) (show 0 ≤ h t-h s by grind)
      grind
  · intro s t l
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (a.inc s t l) (b.unit t).1)
      (Rat.mul_le_mul_of_nonneg_left (b.inc s t l) (a.unit s).1)

end Up

theorem rolls {e : Law} {X : Column} (h : Agrees e X) (k : Nat) :
    Up e (fun s => residual k (roll X s)) (residual k (values X)) changeCap := by
  have qn : 0 ≤ q := by decide +kernel
  have pn : 0 ≤ p := by decide +kernel
  have h₀ := (Signal.ofRoll h 0 (by decide)).scale qn
  have h₁ := (Signal.ofRoll h 1 (by decide)).scale qn
  have h₂ := ((Signal.ofRoll h 2 (by decide)).scale qn).add
    ((Signal.ofRoll h 0 (by decide)).scale pn)
  have a (j : Nat) (s : Rat) : q * roll X s j ≤ 1 := by
    have t := Rat.mul_le_mul_of_nonneg_left ((X j).roll_unit s).2 qn
    have l : q ≤ 1 := by decide +kernel
    unfold roll;grind
  have b (s : Rat) : q * roll X s 2 + p * roll X s 0 ≤ 1 := by
    have z := Rat.mul_le_mul_of_nonneg_left ((X 2).roll_unit s).2 qn
    have t := Rat.mul_le_mul_of_nonneg_left ((X 0).roll_unit s).2 pn
    have l : q+p ≤ 1 := by decide +kernel
    unfold roll;grind
  have v₀ := Up.fromHit h₀ (a 0) (by decide +kernel) k 0
  have v₁ := Up.fromHit h₁ (a 1) (by decide +kernel) k 1
  have v₂ := Up.fromHit h₂ b (by decide +kernel) k 2
  rw [show changeCap = q*(1/30)+q*(1/30)+(q*(1/30)+p*(1/30)) by decide +kernel]
  exact (v₀.mul v₁).mul v₂

theorem residual_unit (X : Column) (k : Nat) :
    0 ≤ residual k (values X) ∧ residual k (values X) ≤ 1 := by
  obtain ⟨e,h,_⟩ := common X X
  have t := rolls h k
  exact ⟨t.pos, Rat.le_trans t.bias (e.hi fun s => (t.unit s).2)⟩

/-- The two covariance contributions in (9), for a fixed assignment of
the late-window maxima. Only the increasing-affine part spends range. -/
theorem factor_loss {e : Law} {f pos neg : Sample} {r b c u v t : Rat}
    (a : Up e f r u) (plus : Signal e pos b v) (minus : Signal e neg c t)
    (cs : c ≤ 1) :
    r*(1+b-c) ≤ e.mean (fun s => f s*(1+pos s-neg s)) + u*v/4 := by
  have c₀ := minus.falls.opposite a.inc e
  have c₁ := a.width.gruss plus.width e
  have g : e.mean (fun s => neg s*f s) = e.mean (fun s => f s*neg s) :=
    e.same (fun _ => Rat.mul_comm ..)
  rw [minus.identity,g] at c₀
  rw [plus.identity] at c₁
  have p₀ := e.lo plus.nn
  rw [plus.identity] at p₀
  have t := Rat.mul_le_mul_of_nonneg_right a.bias (show 0 ≤ 1+b-c by grind)
  have d (s : Rat) : f s*(1+pos s-neg s) = f s+f s*pos s-f s*neg s := by grind
  rw [e.same d,e.sub,e.add]
  grind

end Offline2087.Price
