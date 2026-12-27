import Candidate.Offline2087.Linear
import Candidate.Offline2087.Fund
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Payment

variable {E : Type} {B : Nat} {l : List E} {x : E → Rat} {r : Nat}

def Independent (l : List E) (c : E → Rat) (B : Nat) : Prop :=
  ∀ f : E → Int, (∀ e ∈ l, (f e).natAbs ≤ 2*B*B) →
    dot l f c = 0 → ∀ e ∈ l, f e=0

theorem independent [DecidableEq E] (nd : l.Nodup) (x : E → Rat) (p : 2*B*B < r) :
    Independent l (perturb l x r) B := by
  intro f h q
  exact no_relation l nd x (by omega) f (fun e u => Nat.lt_of_le_of_lt (h e u) p) q

namespace Line
variable {f g : Line E} {c : E → Rat} {t : Rat}

theorem proportional (data : Independent l c B) (u : f.Short B) (v : g.Short B)
    (a : f.eval l c t=0) (b : g.eval l c t=0) :
    ∀ e ∈ l, g.a*f.u e=f.a*g.u e := by
  let h := (f.scale g.a).plus (g.scale (-f.a))
  have z : h.a=0 := by unfold h plus scale;grind
  have y : h.eval l c t = 0 := by
    unfold h;rw [add_eval,mul_eval,mul_eval,a,b];grind
  rw [eval,z,Rat.intCast_zero,Rat.zero_mul,Rat.zero_add] at y
  have size : h.Short (2*B*B) := by
    apply ((u.mul g.a).add (v.mul (-f.a))).le
    rw [Int.natAbs_neg,Nat.mul_assoc]
    have := Nat.mul_le_mul_right B u.1;have := Nat.mul_le_mul_right B v.1
    omega
  intro e m
  have e₀ := data _ (fun e _ => size.2 e) y e m
  unfold h plus scale at e₀
  grind

theorem independent_zero (data : Independent l c B) (pos : 0<B) (u : f.Short B)
    (a : f.eval l c t=0) (b : f.a=0) :
    ∀ e ∈ l, f.u e=0 := by
  rw [eval,b,Rat.intCast_zero,Rat.zero_mul,Rat.zero_add] at a
  have h : B ≤ 2*B*B := by
    have := Nat.mul_le_mul_left (2*B) pos
    omega
  exact data _ (fun e _ => Nat.le_trans (u.2 e) h) a

theorem no_new_edge (data : Independent l c B) (pos : 0<B)
    (u : f.Short B) (v : g.Short B) (a : f.eval l c t=0) (b : g.eval l c t=0)
    (live : ∃ e ∈ l, f.u e ≠ 0) {k : E} (m : k ∈ l) (old : f.u k=0) :
    g.u k=0 := by
  have ne : f.a ≠ 0 := by
    intro h;obtain ⟨e,q,r⟩ := live
    exact r (independent_zero data pos u a h _ q)
  have r := proportional data u v a b _ m
  rw [old,Int.mul_zero] at r
  exact (Int.mul_eq_zero.mp r.symm).resolve_left ne

variable [DecidableEq E]
def unit (k : E) (n : Nat) : Line E :=
  ⟨0,fun j => if j=k then ((2^n:Nat):Int) else 0⟩

theorem unit_eval (nd : l.Nodup) {e : E} (m : e ∈ l)
    (n : Nat) (c : E → Rat) (t : Rat) :
    (unit e n).eval l c t = ((2^n:Nat):Rat)*c e := by
  have q := sum_one nd m (fun x => ((2^n:Nat):Rat)*c x)
  simp only [unit,eval,dot,Rat.intCast_zero,Rat.zero_mul,Rat.zero_add]
  apply Eq.trans _ q
  apply sumOn_congr;intro k _
  by_cases h : k=e
  · subst k;simp
  · have hh : e ≠ k := Ne.symm h
    simp [h,hh]

theorem unit_small (k : E) (n : Nat) : (unit k n).Short (2^n) :=
  ⟨Nat.zero_le _,fun u => by unfold unit;dsimp only;split <;> simp⟩

end Line

theorem Rep.price [DecidableEq E] (nd : l.Nodup) {S : List E} {e : E}
    (m : e ∈ l) (u : e ∈ S) (n : Nat) (c : E → Rat) :
    Rep l c S n (2^n) (fun _ => c e) := by
  refine ⟨Line.unit e n,Line.unit_small e n,?_,fun t => (Line.unit_eval nd m n c t).symm⟩
  intro k h
  have ne : k≠e := fun p => h (p.symm ▸ u)
  simp [Line.unit,ne]

end Offline2087.Growth
