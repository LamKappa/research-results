import Candidate.PriceSelector

namespace OnlineRTSP
variable {α β : Type}

theorem sum_empty (l : List α) : sumOn l (fun _ => 0) = 0 := by
  rw [sumOn_constant,Rat.mul_zero]

theorem sum_pos {l : List α} {f : α → Rat} (h : ∀ i ∈ l, 0 ≤ f i) : 0 ≤ sumOn l f := by
  rw [←sum_empty l]
  exact sumOn_mono l h

theorem sum_left_scale (l : List α) (c : Rat) (f : α → Rat) :
    sumOn l (fun i => c * f i) = c * sumOn l f := by
  rw [Rat.mul_comm c (sumOn _ _),←sum_scale]
  exact sumOn_congr _ (fun _ _ => Rat.mul_comm ..)

theorem sum_subtract (l : List α) (f g : α → Rat) :
    sumOn l (fun i => f i - g i) = sumOn l f - sumOn l g := by
  induction l with
  | nil => change 0=(0:Rat)-0;grind
  | cons i is ih =>
    change f i - g i + sumOn is _ = f i + sumOn is _ - (g i + sumOn is _)
    rw [ih];grind

theorem sum_exchange (l : List α) (m : List β) (f : α → β → Rat) :
    sumOn l (fun a => sumOn m (f a)) = sumOn m (fun b => sumOn l (fun a => f a b)) := by
  induction l with
  | nil => exact (sum_empty _).symm
  | cons i is ih =>
    change sumOn m (f i)+sumOn is _ = sumOn m (fun b => f i b + sumOn is (fun a => f a b))
    rw [sumOn_add,ih]

theorem sum_divide (l : List α) (f : α → Rat) (d : Rat) :
    sumOn l (fun i => f i/d) = sumOn l f / d := by
  simp only [Rat.div_def,sum_scale]

theorem sum_bilinear (l : List α) (f g : α → Rat) (t : Rat) :
    sumOn l (fun i => Pricing.blend (f i) (g i) t) =
      Pricing.blend (sumOn l f) (sumOn l g) t := by
  unfold Pricing.blend
  rw [sumOn_add,sum_left_scale,sum_left_scale]

namespace Pricing
def slot (s : Side) (i : Nat) : Rat :=
  (((cells s.prices)[i]?.getD 0 : Nat) : Rat)/2000000000

def level (v : Region) (t : Rat) (j : Nat) : Rat :=
  blend (slot v.left j) (slot (rightSide v) j) t

theorem nat_sum_cast (l : List Nat) :
    sumOn l (fun i => (i:Rat)) = (l.sum:Rat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (x:Rat) + sumOn xs _ = _
    rw [ih,List.sum_cons,Rat.natCast_add]

theorem enumerate (l : List Nat) :
    (List.range l.length).map (fun i => l[i]?.getD 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i left right
    rw [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem right]
    rfl

theorem slot_sum (s : Side) (n : Nat) (h : (cells s.prices).length = n) :
    sumOn (List.range n) (slot s) = ((cells s.prices).sum:Rat)/2000000000 := by
  subst n
  have a := enumerate (cells s.prices)
  have z := congrArg (fun xs : List Nat => sumOn xs (fun v => (v:Rat))) a
  rw [sum_map,nat_sum_cast] at z
  unfold slot
  rw [sum_divide,z]

def extraPrice (v : Region) : Rat :=
  ((v.premium:Rat)-3*(v.credited:Rat))/2000000000

def credit (v : Region) (t : Rat) : Rat :=
  blend ((v.left.income:Rat)/1000000000) (((rightSide v).income:Rat)/1000000000) t
def fault (v : Region) (t : Rat) : Rat :=
  blend ((v.left.surcharge:Rat)/1000000000) (((rightSide v).surcharge:Rat)/1000000000) t

theorem slot_first (s : Side) : slot s 0 = (((cells s.prices).headD 0:Nat):Rat)/2000000000 := by
  unfold slot
  cases cells s.prices <;> rfl

theorem price_identity (v : Region) (t : Rat) :
    H v t = level v t 0 + extraPrice v + fault v t := by
  unfold H pressure level extraPrice fault blend
  rw [slot_first,slot_first]
  grind

theorem all_slots_identity {v : Region} (good : verified v = true) (t : Rat) :
    V v t = 3/2*((v.credited:Rat)/1000000000) + credit v t -
      sumOn (List.range v.n) (level v t) / (v.n:Rat) := by
  obtain ⟨hn,_,_,_,a,b⟩ := valid_region good
  have na := (ends hn a).1
  have nb := (ends hn b).1
  have nz := Rat.natCast_pos.mpr hn
  unfold V credit level
  rw [sum_bilinear,slot_sum _ _ na,slot_sum _ _ nb]
  unfold revenue blend
  have mul : ((v.n):Rat) * ((v.n):Rat)⁻¹ = 1 :=
    Rat.mul_inv_cancel _ (Rat.ne_of_gt nz)
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

end Pricing
end OnlineRTSP
