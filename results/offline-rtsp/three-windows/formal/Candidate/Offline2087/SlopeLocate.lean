import Candidate.Offline2087.SlopeSync

namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network Growth Quota
variable {V : Type} [DecidableEq V] {b : Scene V} {x y : Rat} {k : Nat}
    {u v : Growth.State V}

theorem Pairing.local_step (p : Pairing b x y k u v) (h : b.Ready)
    (l : 0≤x) (r : 0≤y) (j : k≤b.steps) :
    let i := b.atPrice x
    let o := b.atPrice y
    Lock b x y (comparisons i u) (comparisons o v) ∧
    (signs (comparisons i u)=signs (comparisons o v) →
       Pairing b x y (k+1) (i.step u) (o.step v)) := by
  have m := h.fits j
  have a := p.marks m
  have q (e : signs (burnList (b.atPrice x) u)=signs (burnList (b.atPrice y) v)) :=
    burning_agree (i:=b.atPrice x) (j:=b.atPrice y) rfl p.groups e
  refine ⟨a.append (fun w => ((p.offers h (q w).1).select m).1),fun w => ?_⟩
  have c := a.split w
  have d := q c.1
  exact p.wind l r h d.1 d.2 (((p.offers h d.1).select m).2 c.2)

theorem matching_prefix (h : b.Ready) (l : 0≤x) (r : 0≤y) (j : k≤b.steps) :
    let a := observed (b.atPrice x) k
    let c := observed (b.atPrice y) k
    Lock b x y a.2 c.2 ∧
      (signs a.2=signs c.2 → Pairing b x y k a.1 c.1) := by
  induction k with
  | zero => exact ⟨.nil,fun _ => origin h l r⟩
  | succ k ih =>
    obtain ⟨a,p⟩ := ih (by omega)
    have t (v) := (p v).local_step h l r (by omega)
    refine ⟨a.append (fun v => (t v).1),fun e => ?_⟩
    have z := a.split e
    exact (t z.1).2 z.2

theorem locally_fixed (h : b.Ready) (l : 0≤x) (r : 0≤y)
    (q : Gap b.test.height x y) (p : Gap b.test.height y x) :
    (b.atPrice x).run.read=(b.atPrice y).run.read := by
  obtain ⟨lock,w⟩ := matching_prefix h l r (Nat.le_refl b.steps)
  have v := w (lock.fixed q p)
  have e := v.bought;have s := v.stops
  rw [ordinary,ordinary] at e s
  change (b.atPrice x).run.bought=(b.atPrice y).run.bought at e
  change (b.atPrice x).run.asleep=(b.atPrice y).run.asleep at s
  unfold Growth.State.read;rw [e,s]

/-- Find the actual zero of the first comparison with opposite signs. -/
def crossing (x y a c : Rat) := (a*y-c*x)/(a-c)

omit [DecidableEq V] in
theorem Short.zero {a c : Rat} (v : Short b x y a c) (d : bit a≠bit c) :
    SmallPoint b.test.height (crossing x y a c) := by
  obtain ⟨n,f,k,_,e,u⟩ := v
  have h : a≠c := by intro r;rw [r] at d;contradiction
  have z : a-c≠0 := by grind
  have pos : 0<((2^n:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have ne : f.a≠0 := by
    intro p
    rw [Line.eval,p,Rat.intCast_zero,Rat.zero_mul,Rat.zero_add] at e u
    have le : a≤c := Rat.le_of_mul_le_mul_left (by rw [e,u];exact Rat.le_refl) pos
    have ge : c≤a := Rat.le_of_mul_le_mul_left (by rw [e,u];exact Rat.le_refl) pos
    exact h (Rat.le_antisymm le ge)
  apply critical_denominator b.test.encoded b.test.positive k _ ne
  let t := crossing x y a c
  have m : t*(a-c)=a*y-c*x := Rat.div_mul_cancel z
  have l := congrArg (fun v => v*c) e
  have r := congrArg (fun v => v*a) u
  have q := congrArg (fun v => v*(f.a:Rat)) m
  unfold Line.eval at l r
  have eq : f.eval b.test.l b.test.c t*(a-c)=0 := by unfold Line.eval;grind
  rcases Rat.mul_eq_zero.mp eq with p|p
  · exact p
  · contradiction

theorem enclosed {a c : Rat} (p : x<y) (d : bit a≠bit c) :
    x≤crossing x y a c ∧ crossing x y a c≤y := by
  unfold bit at d
  by_cases h : 0<a
  · have n : c≤0 := by grind
    have z : 0<a-c := by grind
    have m : crossing x y a c*(a-c)=a*y-c*x := Rat.div_mul_cancel (Rat.ne_of_gt z)
    have v := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt p) (Rat.le_of_lt h)
    have w := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt p) (show 0≤-c by grind)
    constructor <;> apply Rat.le_of_mul_le_mul_right _ z <;> grind
  · have n : 0<c := by grind
    have z : 0<c-a := by grind
    have m : crossing x y a c*(a-c)=a*y-c*x := Rat.div_mul_cancel (by grind)
    have v := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt p) (Rat.le_of_lt n)
    have w := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt p) (show 0≤-a by grind)
    constructor <;> apply Rat.le_of_mul_le_mul_right _ z <;> grind
end Offline2087.Parametric
