import Candidate.RateFit
namespace OnlineRTSP.Listing
open Deterministic
variable {f g : Poly2} {p h u v a b X z k : Rat} {i : Nat}
    {l : List (Rat × Rat)} {m : Model}


def plus (f g : Poly2) : Poly2 := ⟨f.k+g.k,f.b+g.b,f.c+g.c⟩
def diff (f g : Poly2) : Poly2 := ⟨f.k-g.k,f.b-g.b,f.c-g.c⟩
def spike (x c : Rat) : Poly2 := ⟨c,-2*c*x,c*x*x⟩
def basic (k : Rat) : Poly2 := ⟨k,0,0⟩

theorem plus_eq (f g : Poly2) (p : Rat) :
    value (plus f g) p=value f p+value g p := by
  simp only [value,plus];grind

theorem diff_eq (f g : Poly2) (p : Rat) :
    value (diff f g) p=value f p-value g p := by
  simp only [value,diff];grind

theorem spike_eq (x c p : Rat) : value (spike x c) p=c*sq (p-x) := by
  simp only [value,spike,sq];grind

theorem basic_eq (k p : Rat) : value (basic k) p=k*sq p := by
  simp only [value,basic,sq];grind

def active (u : Rat) : List (Rat × Rat) → Poly2
  | [] => basic 0
  | (p,c)::l => if p ≤ u then plus (spike p c) (active u l) else active u l

def clear (u v : Rat) (l : List (Rat × Rat)) := l.all (fun a => decide (a.1 ≤ u ∨ v ≤ a.1))

theorem piece_exact (ok : clear u v l=true) (lo : u ≤ p) (hi : p ≤ v) :
    fees l p=value (active u l) p := by
  induction l with
  | nil => rw [active,basic_eq,Rat.zero_mul];rfl
  | cons a l ih =>
    obtain ⟨x,c⟩ := a
    change (decide (x ≤ u ∨ v ≤ x) && clear u v l)=true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rule,h⟩ := ok
    change c*sq (positive (p-x))+fees l p=_
    rw [ih h,active]
    split
    · rw [plus_eq,spike_eq,show positive (p-x)=p-x by unfold positive;grind]
    · rw [show positive (p-x)=0 by unfold positive;grind,sq,Rat.zero_mul,Rat.mul_zero,Rat.zero_add]

def atPoint (m : Model) (u : Rat) := plus m.base (active u m.pieces)

theorem atPoint_eq (ok : clear u v m.pieces=true) (lo : u ≤ p) (hi : p ≤ v) :
    flat m p=value (atPoint m u) p := by
  rw [flat,atPoint,plus_eq,piece_exact ok lo hi]

def slope (f : Poly2) (u : Rat) := 2*f.k*u+f.b

def safe (f : Poly2) (u v : Rat) :=
  decide (0 ≤ value f u ∧ 0 ≤ value f v ∧
    (f.k ≤ 0 ∨ 0 ≤ slope f u ∨ slope f v ≤ 0 ∨ f.b*f.b ≤ 4*f.k*f.c))

theorem safe_all (tested : safe f u v=true) (lo : u ≤ p) (hi : p ≤ v) : 0 ≤ value f p := by
  obtain ⟨left,right,types⟩ := of_decide_eq_true tested
  have fromL (t : 0 ≤ f.k*(p+u)+f.b) : 0 ≤ value f p := by
    have := Rat.mul_nonneg (by grind : 0 ≤ p-u) t
    unfold value at *;grind
  have fromR (t : f.k*(p+v)+f.b ≤ 0) : 0 ≤ value f p := by
    have := Rat.mul_nonneg (by grind : 0 ≤ v-p) (show 0 ≤ -(f.k*(p+v)+f.b) by grind)
    unfold value at *;grind
  by_cases neg : f.k ≤ 0
  · have := Rat.mul_nonneg (show 0 ≤ -f.k by grind) (show 0 ≤ v-u by grind)
    by_cases z : 0 ≤ f.k*(p+u)+f.b
    · exact fromL z
    · exact fromR (by grind)
  · have pos : 0 < f.k := by grind
    rcases types with h|h|h|h
    · contradiction
    · have := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt pos)
      apply fromL;unfold slope at h;grind
    · have := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt pos)
      apply fromR;unfold slope at h;grind
    · have := sq_nn (2*f.k*p+f.b)
      apply Rat.le_of_mul_le_mul_left _ (show 0 < 4*f.k by grind)
      unfold sq value at *;grind

end OnlineRTSP.Listing
