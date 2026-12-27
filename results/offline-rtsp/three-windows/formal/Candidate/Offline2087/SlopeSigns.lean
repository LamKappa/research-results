import Candidate.Offline2087.Bracket

/-! Appendix D.5, alternative affine comparison method. Two complete
numeric traces determine the affine tests on their common decision
prefix, through and including its first discrepancy. -/
namespace Offline2087.Parametric

def bit (x : Rat) := decide (0<x)
def blend (t x y : Rat) := (1-t)*x+t*y
def unit (t : Rat) := 0≤t ∧ t≤1
theorem join_bits {a b : Bool} {l r : List Bool} (h : a=b) (p : l=r) : a::l=b::r := by
  rw [h,p]
def signs (l : List Rat) := l.map bit

theorem blend_fixed (t x : Rat) : blend t x x=x := by unfold blend;grind
theorem blend_sub (t x y a b : Rat) :
    blend t x y-blend t a b = blend t (x-a) (y-b) := by unfold blend;grind
theorem blend_plus (t x y a b : Rat) :
    blend t x y+blend t a b = blend t (x+a) (y+b) := by unfold blend;grind
theorem blend_scale (t x y c : Rat) :
    blend t x y*c = blend t (x*c) (y*c) := by unfold blend;grind
theorem blend_div (t x y c : Rat) :
    blend t x y/c = blend t (x/c) (y/c) := by
  rw [Rat.div_def,Rat.div_def,Rat.div_def,blend_scale]
theorem blend_bounds {t : Rat} (h : unit t) {x y : Rat} (p : x≤y) :
    x≤blend t x y ∧ blend t x y≤y := by
  have := Rat.mul_le_mul_of_nonneg_left p h.1
  have := Rat.mul_le_mul_of_nonneg_left p (show 0≤1-t by have := h.2;grind)
  unfold blend;grind

theorem sign_determined {t x y : Rat} (h : unit t) (p : bit x=bit y) :
    bit x=bit (blend t x y) := by
  by_cases v : x≤y
  · have := blend_bounds h v
    unfold bit at *;grind
  · have k := blend_bounds (t:=1-t) (x:=y) (y:=x)
      (by unfold unit at *;grind) (by grind)
    rw [show blend (1-t) y x=blend t x y by unfold blend;grind] at k
    unfold bit at *;grind

inductive Trace (t : Rat) : List Rat → List Rat → List Rat → Prop
  | empty : Trace t [] [] []
  | cons {x y : Rat} {l r z : List Rat}
      (rest : bit x=bit y → Trace t l r z) :
      Trace t (x::l) (y::r) (blend t x y::z)

variable {t : Rat} {l r u v z w : List Rat}
namespace Trace

theorem split (h : Trace t l r z) (e : signs (l++u)=signs (r++v)) :
    signs l=signs r ∧ signs u=signs v := by
  induction h with
  | empty => exact ⟨rfl,e⟩
  | cons p ih =>
    simp only [signs,List.cons_append,List.map_cons,List.cons.injEq] at e
    obtain ⟨a,b⟩ := ih e.1 e.2
    exact ⟨join_bits e.1 a,b⟩

theorem append (h : Trace t l r z) (more : signs l=signs r → Trace t u v w) :
    Trace t (l++u) (r++v) (z++w) := by
  induction h with
  | empty => exact more rfl
  | cons p ih =>
    rw [List.cons_append,List.cons_append,List.cons_append]
    exact .cons (fun e => ih e (fun h => more (join_bits e h)))

theorem interior (h : Trace t l r z) (p : unit t) (e : signs l=signs r) :
    signs l=signs z := by
  induction h with
  | empty => rfl
  | cons f ih =>
    simp only [signs,List.map_cons,List.cons.injEq] at e
    exact join_bits (sign_determined p e.1) (ih e.1 e.2)
end Trace

def common : List Rat → List Rat → Nat
  | a::l,b::r => if bit a=bit b then common l r+1 else 0
  | _,_ => 0

def first : List Rat → List Rat → Option (Rat×Rat)
  | a::l,b::r => if bit a=bit b then first l r else some (a,b)
  | _,_ => none

theorem limit (l r : List Rat) : common l r≤l.length := by
  induction l generalizing r with
  | nil => simp [common]
  | cons a l ih =>
    cases r with
    | nil => simp [common]
    | cons b r =>
      have := ih r
      rw [common,List.length_cons];split <;> omega

theorem Trace.witness (h : Trace t l r z) (u : signs l≠signs r) :
    ∃ a b, first l r=some (a,b) ∧ bit a≠bit b := by
  induction h with
  | empty => exact False.elim (u rfl)
  | @cons a b l r z h ih =>
    by_cases p : bit a=bit b
    · rw [first,ite_eq_left p]
      exact ih p (fun e => u (join_bits p e))
    · exact ⟨a,b,by rw [first,ite_eq_right p],p⟩

/-- Refining to either side makes at least the first differing test common. -/
theorem Trace.longer {a b : Rat} (h : Trace t l r z) (p : unit t)
    (w : first l r=some (a,b)) :
    (bit a=bit (blend t a b) → common l r < common l z) ∧
    (bit b=bit (blend t a b) → common l r < common z r) := by
  induction h with
  | empty => contradiction
  | @cons x y l r q h ih =>
    by_cases e : bit x=bit y
    · rw [first,ite_eq_left e] at w
      have f := sign_determined p e
      have u := ih e w
      rw [common,ite_eq_left e]
      have left : common (x::l) (blend t x y::q)=common l q+1 := by rw [common,ite_eq_left f]
      have right : common (blend t x y::q) (y::r)=common q r+1 := by rw [common,ite_eq_left (f.symm.trans e)]
      rw [left,right]
      constructor
      · intro t;have := u.1 t;omega
      · intro t;have := u.2 t;omega
    · rw [first,ite_eq_right e] at w
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj w)
      rw [common,ite_eq_right e]
      constructor
      · intro v;rw [common,ite_eq_left v];omega
      · intro v;rw [common,ite_eq_left v.symm];omega

end Offline2087.Parametric
