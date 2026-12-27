import Candidate.Offline2087.Digits

/-! The short linear forms from Appendix D.5. One power of two is cleared
per time step. The only variables are the trial parameter and perturbed
prices. The support restriction remembers which edge variables have
actually occurred. -/
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network
abbrev Curve := Rat → Rat
variable {E : Type}

structure Line (E : Type) where
  a : Int
  u : E → Int

namespace Line
variable (f : Line E)
def eval (l : List E) (cost : E → Rat) (t : Rat) := (f.a:Rat)*t+dot l f.u cost
def Short (B : Nat) := f.a.natAbs ≤ B ∧ ∀ e, (f.u e).natAbs ≤ B
def Uses (S : List E) := ∀ e, e ∉ S → f.u e=0
def plus (g : Line E) : Line E := ⟨f.a+g.a,fun e => f.u e+g.u e⟩
def scale (c : Int) : Line E := ⟨c*f.a,fun e => c*f.u e⟩
def zero (E : Type) : Line E := ⟨0,fun _ => 0⟩

theorem add_eval (g : Line E) (l : List E) (cost : E → Rat) (t : Rat) :
    (f.plus g).eval l cost t = f.eval l cost t+g.eval l cost t := by
  have u : dot l (f.plus g).u cost = dot l f.u cost+dot l g.u cost := by
    unfold dot;rw [←sumOn_add];apply sumOn_congr
    intro e _;rw [plus];simp only [Rat.intCast_add];grind
  rw [eval,u,eval,eval]
  simp only [plus,Rat.intCast_add];grind

theorem mul_eval (c : Int) (l : List E) (cost : E → Rat) (t : Rat) :
    (f.scale c).eval l cost t = (c:Rat)*f.eval l cost t := by
  have u : dot l (f.scale c).u cost = (c:Rat)*dot l f.u cost := by
    unfold dot;rw [←sum_left];apply sumOn_congr
    intro e _;simp only [scale,Rat.intCast_mul];grind
  rw [eval,u,eval]
  simp only [scale,Rat.intCast_mul];grind

variable {f} {g : Line E} {S : List E} {B H : Nat}

theorem Short.add (a : f.Short B) (b : g.Short H) : (f.plus g).Short (B+H) :=
  ⟨Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add a.1 b.1),fun e =>
    Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (a.2 e) (b.2 e))⟩

theorem Short.mul (a : f.Short B) (c : Int) : (f.scale c).Short (c.natAbs*B) := by
  unfold Short scale
  simp only [Int.natAbs_mul]
  exact ⟨Nat.mul_le_mul_left _ a.1,fun e => Nat.mul_le_mul_left _ (a.2 e)⟩

theorem Short.le (a : f.Short B) (h : B ≤ H) : f.Short H :=
  ⟨Nat.le_trans a.1 h,fun e => Nat.le_trans (a.2 e) h⟩
theorem Uses.add (a : f.Uses S) (b : g.Uses S) : (f.plus g).Uses S :=
  fun e h => by simp [plus,a e h,b e h]
theorem Uses.mul (a : f.Uses S) (c : Int) : (f.scale c).Uses S :=
  fun e h => by simp [scale,a e h]
theorem Uses.le (a : f.Uses S) {T : List E} (h : S ⊆ T) : f.Uses T :=
  fun e k => a e (fun v => k (h v))

end Line

def Rep (l : List E) (c : E → Rat) (S : List E) (n B : Nat) (f : Curve) : Prop :=
  ∃ r : Line E, r.Short B ∧ r.Uses S ∧
    ∀ x, ((2^n:Nat):Rat)*f x = r.eval l c x

namespace Rep
variable {l S T : List E} {c : E → Rat} {n B H : Nat} {f g : Curve}

theorem zero (l : List E) (c : E → Rat) (S : List E) (n B : Nat) :
    Rep l c S n B (fun _ => 0) := by
  refine ⟨Line.zero E,⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩,fun _ _ => rfl,?_⟩
  intro t
  simp only [Line.zero,Line.eval,dot,Rat.intCast_zero,Rat.mul_zero,Rat.zero_mul,all_zero,
    Rat.zero_add]

theorem le (h : Rep l c S n B f) (s : S ⊆ T) (b : B ≤ H) : Rep l c T n H f := by
  obtain ⟨r,a,u,e⟩ := h;exact ⟨_,a.le b,u.le s,e⟩

theorem add (a : Rep l c S n B f) (b : Rep l c S n H g) :
    Rep l c S n (B+H) (fun t => f t+g t) := by
  obtain ⟨x,h,p,e⟩ := a;obtain ⟨y,k,q,v⟩ := b
  exact ⟨_,h.add k,p.add q,fun t => by rw [Rat.mul_add,e,v,Line.add_eval]⟩

theorem mul (a : Rep l c S n B f) (z : Int) :
    Rep l c S n (z.natAbs*B) (fun t => (z:Rat)*f t) := by
  obtain ⟨x,h,p,e⟩ := a
  refine ⟨_,h.mul z,p.mul z,fun t => ?_⟩
  rw [Line.mul_eval,← e]
  grind

theorem sub (a : Rep l c S n B f) (b : Rep l c S n H g) :
    Rep l c S n (B+H) (fun t => f t-g t) := by
  have u := a.add (b.mul (-1))
  rwa [show Int.natAbs (-1)=1 by rfl,Nat.one_mul,
    show (fun t => f t+((-1:Int):Rat)*g t)=(fun t => f t-g t) by
      funext t;rw [Rat.intCast_neg,Rat.intCast_one];grind] at u

theorem next (a : Rep l c S n B f) : Rep l c S (n+1) (2*B) f := by
  obtain ⟨x,h,p,e⟩ := a
  refine ⟨_,h.mul 2,p.mul 2,fun t => ?_⟩
  rw [Line.mul_eval,←e,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat,Rat.intCast_ofNat]
  grind

theorem half (a : Rep l c S n B f) : Rep l c S (n+1) B (fun t => f t/2) := by
  obtain ⟨x,h,p,e⟩ := a
  refine ⟨_,h,p,fun t => ?_⟩
  rw [←e,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat]
  grind

theorem slope (S l : List E) (c : E → Rat) (v : Nat) :
    Rep l c S 0 v (fun t => t*(v:Rat)) := by
  refine ⟨⟨v,fun _ => 0⟩,⟨by simp,fun _ => Nat.zero_le _⟩,fun _ _ => rfl,?_⟩
  intro x
  simp only [Line.eval,dot,Rat.intCast_zero,Rat.zero_mul,all_zero,Rat.intCast_natCast,Nat.pow_zero,
    Rat.natCast_ofNat]
  grind

end Rep
end Offline2087.Growth
