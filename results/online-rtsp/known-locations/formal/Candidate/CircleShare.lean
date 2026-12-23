import Candidate.CircleMean
namespace OnlineRTSP.Circle
open Network
variable {R h x y p q : Rat} {b : List Rat} {f g F G : Rat → Rat}


def inside (p x h : Rat) := x ≤ p ∧ p < x+h

instance insideDec (p x h : Rat) : Decidable (inside p x h) := by unfold inside;infer_instance

def eitherCopy (p R h x : Rat) := inside p x h ∨ inside (p+R) x h

instance copiesDec (p R h x : Rat) : Decidable (eitherCopy p R h x) := by
  unfold eitherCopy;infer_instance

def pct (p R h x : Rat) : Rat := if eitherCopy p R h x then 1 else 0

def unit (a z : Rat) : Rat := if z ≤ a then 1 else 0

theorem unit_prim (m : p ∈ b) (R : Rat) :
    Primitive b R (unit p) (fun z => min z p) := by
  constructor;intro a z _ _ _ quiet
  have := quiet _ m;unfold unit
  split <;> grind

theorem Primitive.plus (u : Primitive b R f F) (v : Primitive b R g G) :
    Primitive b R (fun t => f t+g t) (fun t => F t+G t) := by
  constructor;intro x y i j k a
  have := u.step _ _ i j k a;have := v.step _ _ i j k a;grind

theorem Primitive.minus (u : Primitive b R f F) (v : Primitive b R g G) :
    Primitive b R (fun t => f t-g t) (fun t => F t-G t) := by
  constructor;intro x y i j k a
  have := u.step _ _ i j k a;have := v.step _ _ i j k a;grind

def teeth (p R h : Rat) := [p,p-h,p+R,p+R-h,p-R]

theorem pct_eq (x p : Rat) (nn : 0 ≤ h) (short : h ≤ R) :
    pct p R h x = (unit p x-unit (p-h) x)+(unit (p+R) x-unit (p+R-h) x) := by
  unfold pct eitherCopy inside unit
  grind

theorem pct_mean (pos : 0 < R) (zero : 0 ≤ p) (last : p ≤ R) (nn : 0 ≤ h) (short : h ≤ R)
    (len : h=R*q) (m : teeth p R h ⊆ b) :
    Mean b R (pct p R h) q := by
  have e1 := (unit_prim (m (show p ∈ teeth p R h by simp [teeth])) R).minus
    (unit_prim (m (show p-h ∈ teeth p R h by simp [teeth])) R)
  have e2 := (unit_prim (m (show p+R ∈ teeth p R h by simp [teeth])) R).minus
    (unit_prim (m (show p+R-h ∈ teeth p R h by simp [teeth])) R)
  have eq := funext (f:=pct p R h) (fun z => pct_eq z p nn short)
  rw [eq]
  refine ⟨_,e1.plus e2,?_⟩
  rw [← len];grind

theorem outside_mean (pos : 0 < R) (zero : 0 ≤ p) (last : p ≤ R) (nn : 0 ≤ h) (short : h ≤ R)
    (len : h=R*q) (m : teeth p R h ⊆ b) :
    Mean b R (fun x => 1-pct p R h x) (1-q) := by
  obtain ⟨F,s,w⟩ := pct_mean pos zero last nn short len m
  obtain ⟨G,t,v⟩ := const_mean b R 1
  exact ⟨_,t.minus s,by grind⟩

theorem multiply_same {A : Rat} (u : Mean b R f A) (c : Rat) :
    Mean b R (fun x => f x*c) (A*c) := by
  rw [Rat.mul_comm A c]
  exact (u.scale c).congr (fun _ _ _ => Rat.mul_comm ..)

end OnlineRTSP.Circle
