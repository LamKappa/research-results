import Candidate.BitPrices
import Candidate.Offline2087.Digits

/-! Coordinate recovery from exact linear values. Select a unique vertex by
positional weights. One additional, globally dominated, objective per
coordinate returns the entry of that very vertex. The integer bound on
weights affects digit length, not the number of points enumerated. -/
namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope

def radix (B D : Nat) := D*D*(B+1)+1
def unit (B D : Nat) := (D*D+1)*(B+1)

theorem pos (B D : Nat) : 0 < radix B D := Nat.zero_lt_succ _

variable {I : Type} [DecidableEq I] {P : List (Plane I)} {l : List I}
    {B K D : Nat} {x y : Vec I}

def key (l : List I) (B D : Nat) (v : I) := (radix B D)^l.idxOf v
def refineAt (l : List I) (B D : Nat) (a v : I) :=
  unit B D * key l B D v + coefficient a v

theorem refine_value (l : List I) (nd : l.Nodup) (x : Vec I) {v : I} (m : v ∈ l) :
    result l (refineAt l B D v) x =
      (unit B D:Rat)*result l (key l B D) x + x v := by
  have h : result l (refineAt l B D v) x =
      (unit B D:Rat)*result l (key l B D) x + result l (coefficient v) x := by
    unfold result Polytope.dot
    rw [←sum_left,←sumOn_add]
    apply sumOn_congr;intro i _
    simp only [Join.cents,refineAt,Rat.natCast_add,Rat.natCast_mul];grind
  rwa [coefficient_value nd m] at h

omit [DecidableEq I] in
theorem multiple (b : clears l x D) :
    ∃ m : Nat, 0 < m ∧ m ≤ D ∧ ∃ t : I → Int, ∀ i ∈ l, (m:Rat)*x i=(t i:Rat) := by
  classical
  obtain ⟨m,p,d,g⟩ := b
  let k := fun i => if e : i ∈ l then (g i e).choose else 0
  exact ⟨m,p,d,k,fun i h => by unfold k;rw [dite_eq_left h];exact (g i h).choose_spec⟩

theorem short_compare {a b : Nat} (lo : a ≤ D) (hi : b ≤ D)
    (x y : Rat) (x₀ : 0 ≤ x) (y₀ : 0 ≤ y) (x₁ : x ≤ (B:Rat)) (y₁ : y ≤ (B:Rat))
    (z : Int) (t : (z:Rat) = (a:Rat)*b*(x-y)) : z.natAbs < radix B D := by
  have q : 0 ≤ (a:Rat)*b := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have m := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul lo hi)
  rw [Rat.natCast_mul,Rat.natCast_mul] at m
  have s := Rat.mul_le_mul_of_nonneg_right m (Rat.natCast_nonneg (a:=B))
  have p := Rat.mul_le_mul_of_nonneg_left (show x-y ≤ B by grind) q
  have r := Rat.mul_le_mul_of_nonneg_left (show y-x ≤ B by grind) q
  have l : (z.natAbs:Rat) ≤ (D:Rat)*D*B := by
    rw [←Rat.intCast_natCast]
    by_cases n : 0 ≤ z
    · rw [show (z.natAbs:Int)=z by omega];grind
    · rw [show (z.natAbs:Int) = -z by omega,Rat.intCast_neg];grind
  rw [←Rat.natCast_mul,←Rat.natCast_mul] at l
  have v := Rat.natCast_le_natCast.mp l
  unfold radix
  rw [Nat.mul_succ];omega

theorem vertex_unique (nd : l.Nodup) (h : basic l (boxed l B P) D)
    (a : valid l (boxed l B P) x) (ap : isolated l (boxed l B P) x)
    (b : valid l (boxed l B P) y) (bp : isolated l (boxed l B P) y)
    (eq : result l (key l B D) x=result l (key l B D) y) :
    ∀ i ∈ l, x i=y i := by
  obtain ⟨r,g,s,u,e⟩ := multiple (h x a ap)
  obtain ⟨q,w,n,v,f⟩ := multiple (h y b bp)
  let z := fun i => (q:Int)*u i-(r:Int)*v i
  have id (i) (m : i ∈ l) : (z i:Rat) = (r:Rat)*q*(x i-y i) := by
    simp only [z,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,←e i m,←f i m]
    grind
  have short (i) (m : i ∈ l) : (z i).natAbs < radix B D := by
    obtain ⟨t,o⟩ := (rectangular nd).mp a |>.1 i m
    obtain ⟨k,d⟩ := (rectangular nd).mp b |>.1 i m
    exact short_compare s n _ _ t k o d _ (id i m)
  have same : Growth.dot l z (Growth.column l (radix B D)) =
      (r:Rat)*q*result l (key l B D) x + (-((r:Rat)*q))*result l (key l B D) y := by
    unfold result Polytope.dot Growth.dot
    rw [←sum_left,←sum_left,←sumOn_add]
    apply sumOn_congr
    intro i m
    rw [id i m]
    have k : Join.cents (key l B D) i=Growth.column l (radix B D) i := rfl
    rw [k];grind
  rw [eq] at same
  have zero : Growth.dot l z (Growth.column l (radix B D)) =
      ((radix B D ^ l.length:Nat):Rat)*(↑(0:Int):Rat) := by rw [same,Rat.intCast_zero];grind
  have p := Growth.digit_unique _ (pos _ _) z nd short 0 zero
  intro i m
  have c := id i m
  rw [p i m,Rat.intCast_zero] at c
  have pos₀ := Rat.mul_pos (Rat.natCast_pos.mpr g) (Rat.natCast_pos.mpr w)
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ pos₀ <;> grind

theorem smaller (l : List I) (nd : l.Nodup) (h : basic l (boxed l B P) D)
    (a : valid l (boxed l B P) x) (ap : isolated l (boxed l B P) x)
    (b : valid l (boxed l B P) y) (bp : isolated l (boxed l B P) y)
    (least : result l (key l B D) x ≤ result l (key l B D) y)
    {v : I} (m : v ∈ l) (localCost : result l (refineAt l B D v) y ≤
      result l (refineAt l B D v) x) :
    result l (key l B D) x=result l (key l B D) y := by
  by_cases s : result l (key l B D) x < result l (key l B D) y
  · obtain ⟨i,u,p,q,z,_⟩ := vertex_number nd (key l B D) h a ap
    obtain ⟨j,w,l',r,k,_⟩ := vertex_number nd (key l B D) h b bp
    have g := rational_gap s z k p l' q r
    have big := Rat.mul_lt_mul_of_pos_right g
      (show (0:Rat)<(B:Rat)+1 by have := Rat.natCast_nonneg (a:=B);grind)
    have eq : (unit B D:Rat)=(grid D:Rat)*((B:Rat)+1) := by
      rw [unit,Rat.natCast_mul,Rat.natCast_add B 1,Rat.natCast_ofNat];rfl
    rw [refine_value _ nd _ m,refine_value _ nd _ m,eq] at localCost
    have t := ((rectangular nd).mp a).1 v m
    have o := ((rectangular nd).mp b).1 v m
    grind
  · grind
end Offline2087.LP
