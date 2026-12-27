import Candidate.ScaleCapacity

/-! Base-R perturbation of the fixed input prices. Digits are numbered
from the least significant end, which reverses the arbitrary edge order
of Appendix D.5. The test is against *all* short integer relations. -/
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network
variable {E : Type}

def dot (l : List E) (u : E → Int) (x : E → Rat) := sumOn l (fun e => (u e:Rat)*x e)

theorem cast_total (l : List E) (u v : E → Int) :
    ∃ z : Int, sumOn l (fun e => (u e:Rat)*(v e:Rat))=(z:Rat) := by
  induction l with
  | nil => exact ⟨0,Rat.intCast_zero.symm⟩
  | cons e l ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨u e*v e+t,?_⟩
    change _+sumOn l _=_
    rw [Rat.intCast_add,Rat.intCast_mul,h]

theorem units (l : List E) (x : E → Rat) (u : E → Int) :
    ∃ z : Int, (Flow.common x l:Rat)*dot l u x=(z:Rat) := by
  let v := fun e => ((Flow.common x l:Rat)*x e).floor
  obtain ⟨z,k⟩ := cast_total l u v
  refine ⟨z,?_⟩
  rw [←k,dot,←sum_left]
  apply sumOn_congr;intro e m
  obtain ⟨t,h⟩ := Flow.scaled_entry x m
  have d : (v e:Rat)=(Flow.common x l:Rat)*x e := by
    unfold v;rw [h,Rat.floor_intCast]
  rw [d];grind

variable [DecidableEq E]
def column (l : List E) (r : Nat) (e : E) : Rat := ((r^l.idxOf e:Nat):Rat)

theorem head_digit {a : E} {l : List E} (n : a ∉ l) (r : Nat) (u : E → Int) :
    dot (a::l) u (column (a::l) r) = (u a:Rat)+(r:Rat)*dot l u (column l r) := by
  have x : column (a::l) r a=1 := by simp [column]
  have t (e) (h : e ∈ l) : column (a::l) r e = (r:Rat)*column l r e := by
    have d : e≠a := fun p => n (p ▸ h)
    have p : (a::l).idxOf e=l.idxOf e+1 := by simp [List.idxOf_cons,Ne.symm d]
    rw [column,column,p,Nat.pow_succ,Nat.mul_comm,Rat.natCast_mul]
  change (u a:Rat)*column (a::l) r a+dot l u _=_
  rw [x,Rat.mul_one,dot,dot,←sum_left]
  apply congrArg ((u a:Rat)+·)
  apply sumOn_congr;intro e m;rw [t e m];grind

theorem digit_sum (l : List E) (r : Nat) (u : E → Int) :
    ∃ z : Int, dot l u (column l r)=(z:Rat) := by
  obtain ⟨z,h⟩ := cast_total l u (fun e => (r^l.idxOf e:Nat))
  refine ⟨z,?_⟩
  simp only [Rat.intCast_natCast] at h;exact h

theorem digit_unique (r : Nat) (rp : 0<r) (u : E → Int) {l : List E} (nd : l.Nodup)
    (small : ∀ e ∈ l, (u e).natAbs < r) (z : Int)
    (eq : dot l u (column l r) = ((r^l.length:Nat):Rat)*z) :
    ∀ e ∈ l, u e=0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨m,h⟩ := List.nodup_cons.mp nd
    rw [head_digit m,List.length_cons,Nat.pow_succ,Rat.natCast_mul] at eq
    obtain ⟨w,p⟩ := digit_sum l r u
    have factor : u a = (r:Int)*(((r^l.length:Nat):Int)*z-w) := by
      apply Rat.intCast_inj.mp
      rw [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,
        Rat.intCast_natCast,←p];grind
    have b : u a=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show (r:Int) ∣ u a from ⟨_,factor⟩) (by simpa using small a (.head _))
    rw [b,Rat.intCast_zero,Rat.zero_add] at eq
    have q : dot l u (column l r) = ((r^l.length:Nat):Rat)*z := by
      have pos : 0 < (r:Rat) := Rat.natCast_pos.mpr rp
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ pos <;> rw [eq] <;> grind
    intro e t
    rcases List.mem_cons.mp t with rfl|k
    · exact b
    · exact ih h (fun x m => small x (.tail _ m)) q e k

def denominator (l : List E) (x : E → Rat) (r : Nat) := Flow.common x l*r^l.length
def perturb (l : List E) (x : E → Rat) (r : Nat) (e : E) :=
  x e+column l r e/(denominator l x r:Rat)

omit [DecidableEq E] in
theorem radix_positive (l : List E) (x : E → Rat) {r : Nat} (rp : 0<r) :
    0 < (denominator l x r:Rat) :=
  Rat.natCast_pos.mpr (Nat.mul_pos (Flow.common_positive ..) (Nat.pow_pos rp))

theorem perturbed_cost (l : List E) (x : E → Rat) {r : Nat} (rp : 0<r) (e : E) :
    (perturb l x r e-x e)*(denominator l x r:Rat)=column l r e := by
  have h := Rat.div_mul_cancel (a:=column l r e)
    (Rat.ne_of_gt (radix_positive l x rp))
  unfold perturb;grind

theorem no_relation (l : List E) (nd : l.Nodup) (x : E → Rat) {r : Nat} (rp : 0<r)
    (u : E → Int) (bound : ∀ e ∈ l, (u e).natAbs < r) (zero : dot l u (perturb l x r)=0) :
    ∀ e ∈ l, u e=0 := by
  let D := (denominator l x r:Rat)
  have eq : D*dot l u (perturb l x r) = D*dot l u x + dot l u (column l r) := by
    unfold dot;rw [←sum_left,←sum_left,←sumOn_add]
    apply sumOn_congr;intro e _
    have p : (perturb l x r e-x e)*D=column l r e := perturbed_cost l x rp e
    rw [←p];grind
  obtain ⟨z,h⟩ := units l x u
  apply digit_unique r rp u nd bound (-z)
  rw [Rat.intCast_neg,←h]
  rw [zero,Rat.mul_zero] at eq
  unfold D denominator at eq
  rw [Rat.natCast_mul] at eq;grind

end Offline2087.Growth
