import Candidate.Offline2087.Average
import Candidate.Offline2087.Columns

/-! One shift, even at knots. All six coordinates can use different
representations of a shared knot without losing monotonicity. -/
namespace Offline2087.Price

def Rising (f : Sample) := ∀ s t, clamp t ≤ clamp s → f t ≤ f s
def Falling (f : Sample) := ∀ s t, clamp t ≤ clamp s → f s ≤ f t
def Spread (f : Sample) (w : Rat) := ∃ a, ∀ s, a ≤ f s ∧ f s ≤ a+w
def UnitRange (f : Sample) := ∀ s, 0 ≤ f s ∧ f s ≤ 1

variable {f g : Sample} {x y c : Rat}

theorem Rising.add (u : Rising f) (v : Rising g) : Rising (fun s => f s + g s) := by
  intro s t h;have := u s t h;have := v s t h;grind

theorem Rising.scale (u : Rising f) (h : 0 ≤ c) : Rising (fun s => c*f s) :=
  fun s t k => Rat.mul_le_mul_of_nonneg_left (u s t k) h

theorem Falling.mul (u : Falling f) (v : Falling g) (a : UnitRange f) (b : UnitRange g) :
    Falling (fun s => f s*g s) := by
  intro s t h
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (u _ _ h) (b s).1)
    (Rat.mul_le_mul_of_nonneg_left (v _ _ h) (a t).1)

theorem UnitRange.mul (a : UnitRange f) (b : UnitRange g) :
    UnitRange (fun s => f s*g s) := by
  intro s
  obtain ⟨p,k⟩ := a s
  obtain ⟨q,n⟩ := b s
  have := Rat.mul_le_mul_of_nonneg_right k q
  exact ⟨Rat.mul_nonneg p q,by grind⟩

theorem Falling.covariance (u : Falling f) (v : Falling g) (e : Law) :
    e.mean f * e.mean g ≤ e.mean (fun s => f s*g s) := by
  apply e.alike
  intro s t
  by_cases h : clamp t ≤ clamp s
  · have a := u s t h
    have b := v s t h
    have := Rat.mul_nonneg (show 0 ≤ f t-f s by grind) (show 0 ≤ g t-g s by grind)
    grind
  · have a := u t s (by grind)
    have b := v t s (by grind)
    exact Rat.mul_nonneg (by grind) (by grind)

theorem Falling.opposite (u : Falling f) (v : Rising g) (e : Law) :
    e.mean (fun s => f s*g s) ≤ e.mean f * e.mean g := by
  have hn : Falling (fun s => (-1)*g s) := by
    intro s t h;have := v s t h;grind
  have z := u.covariance hn e
  rw [e.scale, e.same (g:=fun s => (-1)*(f s*g s))
    (f:=fun s => f s * ((-1)*g s)) (fun _ => by grind),e.scale] at z
  grind

theorem Spread.constant (v : Rat) : Spread (fun _ => v) 0 :=
  ⟨v,fun _ => by grind⟩

theorem Spread.le (a : Spread f x) (k : x ≤ y) : Spread f y := by
  obtain ⟨b,h⟩ := a;exact ⟨b,fun s => by have := h s;grind⟩

theorem Spread.neg (a : Spread f x) (v : Rat) : Spread (fun s => v-f s) x := by
  obtain ⟨b,h⟩ := a;exact ⟨v-b-x,fun s => by have := h s;grind⟩

theorem Spread.add (a : Spread f x) (b : Spread g y) :
    Spread (fun s => f s + g s) (x+y) := by
  obtain ⟨i,h⟩ := a;obtain ⟨j,k⟩ := b
  exact ⟨i+j,fun s => by have := h s;have := k s;grind⟩

theorem Spread.scale (a : Spread f x) (h : 0 ≤ c) :
    Spread (fun s => c*f s) (c*x) := by
  obtain ⟨b,q⟩ := a
  refine ⟨c*b,fun s => ?_⟩
  have := Rat.mul_le_mul_of_nonneg_left (q s).2 h
  exact ⟨Rat.mul_le_mul_of_nonneg_left (q s).1 h,by grind⟩

theorem Spread.mul (a : Spread f x) (b : Spread g y)
    (fc : UnitRange f) (gc : UnitRange g) : Spread (fun s => f s*g s) (x+y) := by
  obtain ⟨i,h⟩ := a;obtain ⟨j,k⟩ := b
  let lo := max i 0
  let low := max j 0
  refine ⟨lo*low,fun s => ?_⟩
  obtain ⟨a₀,a₁⟩ := fc s
  obtain ⟨b₀,b₁⟩ := gc s
  obtain ⟨p₀,p₁⟩ := h s
  obtain ⟨q₀,q₁⟩ := k s
  have m : 0 ≤ lo ∧ lo ≤ f s ∧ f s ≤ lo+x := by unfold lo;grind
  have n : 0 ≤ low ∧ low ≤ g s ∧ g s ≤ low+y := by unfold low;grind
  have s₀ := Rat.mul_le_mul_of_nonneg_right m.2.1 n.1
  have s₁ := Rat.mul_le_mul_of_nonneg_left n.2.1 a₀
  have s₂ := Rat.mul_le_mul_of_nonneg_right b₁ (show 0 ≤ f s-lo by grind)
  have s₃ := Rat.mul_le_mul_of_nonneg_right (show lo ≤ 1 by grind) (show 0 ≤ g s-low by grind)
  grind

theorem Spread.gruss (a : Spread f x) (b : Spread g y) (e : Law) :
    4*(e.mean f * e.mean g - e.mean (fun s => f s*g s)) ≤ x*y := by
  obtain ⟨i,h⟩ := a;obtain ⟨j,k⟩ := b
  exact e.gruss f g i j x y h k

def Location.index (x : Location) (s : Rat) := if clamp s < x.off then x.idx+1 else x.idx
def Location.roll (x : Location) (s : Rat) := (x.index s:Rat)/30
theorem Location.index_le (x : Location) (s : Rat) : x.index s ≤ 30 := by
  have := x.lt;unfold index;split <;> omega

theorem Location.roll_unit (x : Location) : UnitRange x.roll := by
  intro s
  have a := Rat.natCast_le_natCast.mpr (x.index_le s)
  rw [Rat.natCast_ofNat] at a
  have b := Rat.natCast_nonneg (a:=x.index s)
  unfold roll;grind

theorem Location.roll_width (x : Location) : Spread x.roll (1/30) := by
  refine ⟨(x.idx:Rat)/30,fun s => ?_⟩
  unfold roll index
  split <;> (try simp only [Rat.natCast_add,Rat.natCast_ofNat]) <;> grind

theorem Location.roll_falls (x : Location) : Falling x.roll := by
  intro s t h
  unfold roll index
  split <;> split <;> (try simp only [Rat.natCast_add,Rat.natCast_ofNat]) <;> grind

theorem clamp_range (s : Rat) : 0 ≤ clamp s ∧ clamp s < 1 := by
  unfold clamp;grind

theorem Location.index_mono {x y : Location} (v : x.value ≤ y.value) (s : Rat) :
    x.index s ≤ y.index s := by
  have a := x.nn;have b := y.hi
  have c := clamp_range s
  unfold value at v
  have e : (x.idx:Rat) ≤ y.idx + 1 := by grind
  have e' : x.idx ≤ y.idx+1 := Rat.natCast_le_natCast.mp
    (by rw [Rat.natCast_add,Rat.natCast_ofNat];exact e)
  by_cases l : x.idx ≤ y.idx
  · by_cases eq : x.idx=y.idx
    · rw [eq] at v
      have : x.off ≤ y.off := by grind
      unfold index;split <;> split <;> grind
    · unfold index;split <;> split <;> omega
  · have eq : x.idx=y.idx+1 := by omega
    rw [eq,Rat.natCast_add,Rat.natCast_ofNat] at v
    have nn : x.off=0 ∧ y.off=1 := by grind
    unfold index
    rw [ite_eq_right (show ¬clamp s < x.off by grind),
      ite_eq_left (show clamp s < y.off by grind)]
    exact Nat.le_of_eq eq

theorem Location.roll_average (x : Location) (e : Law) (h : e.mean (toss x.off)=x.off) :
    e.mean x.roll = x.value := by
  have k : x.roll = (fun s => ((x.idx:Rat)+toss x.off s)*(1/30)) := by
    funext s
    unfold roll index toss
    split <;> (try simp only [Rat.natCast_add,Rat.natCast_ofNat]) <;> grind
  rw [k,e.right,e.add,e.const,h,value];grind

theorem Location.price_average (x : Location) (e : Law) (h : e.mean (toss x.off)=x.off)
    (k : Nat → Nat) :
    e.mean (fun s => (k (x.index s):Rat)) = linear k x.idx x.off := by
  have val (s : Rat) : (k (x.index s):Rat) =
      (k x.idx:Rat)+toss x.off s*((k (x.idx+1):Rat)-k x.idx) := by
    unfold index toss;split <;> grind
  rw [e.same val,e.add,e.right,e.const,h,linear]
  grind

end Offline2087.Price
