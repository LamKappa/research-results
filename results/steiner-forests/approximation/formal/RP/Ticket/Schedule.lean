import RP.Ticket.Average
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] [QCode I]
  {A : Finset I} {F : Fam I} {k d : ℕ}

/-- At each step the previous list is computed just once. -/
def stabilize (A : Finset I) (F : Fam I) (k d : ℕ) : ℕ → List (Selection I)
 | 0 => []
 | t+1 =>
    let l := stabilize A F k d t
    weighted A (load d l) k d F :: l

theorem duration (A : Finset I) (F : Fam I) (k d t : ℕ) :
    (stabilize A F k d t).length=t := by
  induction t with
  | zero => rfl
  | succ n ih => simp [stabilize,ih]

theorem admits (hb : bounded F k) (A : Finset I) (d t : ℕ) :
    ∀ z ∈ stabilize A F k d t, Useful A F z (width k d) := by
  induction t with
  | zero => simp [stabilize]
  | succ n ih =>
    intro z hz
    rw [stabilize] at hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact weighted_correct hb .. 
    exact ih z h

theorem stabilizes (hb : bounded F k) (hd : 0<d) (A : Finset I) (t : ℕ) :
    energy A d (stabilize A F k d t) ≤ (t:ℚ)*A.card := by
  induction t with
  | zero => simp [energy,stabilize,load,count]
  | succ n ih =>
    rw [stabilize,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (grow hb hd A _).trans (add_le_add ih le_rfl)

def steps (size d : ℕ) := 1 + size*(2*d)^2

theorem square_budget (n d : ℕ) (hd : 0<d) :
    (steps n d:ℚ)*n ≤ ((steps n d:ℚ)*frac (2*d))^2 := by
  have hh : (0:ℚ)<2*d := by positivity
  have h : (n:ℚ)*(2*d)^2 ≤ steps n d := by
    unfold steps
    push_cast
    exact le_add_of_nonneg_left zero_le_one
  rw [mul_pow,frac,div_pow,Nat.cast_mul,Nat.cast_ofNat,one_pow,←mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) (steps n d))]

def schedule (A : Finset I) (F : Fam I) (k d : ℕ) :=
  stabilize A F k (2*d) (steps A.card d)

theorem schedule_length (A : Finset I) (F : Fam I) (k d : ℕ) :
    (schedule A F k d).length = 1 + A.card*(2*d)^2 := duration .. 

theorem schedule_useful (hb : bounded F k) (A : Finset I) (d : ℕ) :
    ∀ z ∈ schedule A F k d, Useful A F z (width k (2*d)) := admits hb A _ _

theorem schedule_rate (hb : bounded F k) (hd : 0<d) (A : Finset I) {i : I} (hi : i ∈ A) :
    count (schedule A F k d) i ≤ ((schedule A F k d).length:ℚ)*frac d := by
  have he := stabilizes hb (show 0 < 2*d by omega) A (steps A.card d)
  let l := schedule A F k d
  have h0 : l.length=steps A.card d := duration ..
  have h1 : load (2*d) l i ^ 2 ≤ ((l.length:ℚ)*frac (2*d))^2 := by
    rw [h0]
    refine le_trans ?_ (he.trans (square_budget A.card d hd))
    exact single_le_sum (f:=fun a => load (2*d) l a^2) (fun _ _ => sq_nonneg _) hi
  have h2 : load (2*d) l i ≤ (l.length:ℚ)*frac (2*d) := by
    nlinarith only [h1,load_nn (2*d) l i,
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) l.length) (frac_nn (2*d))]
  have heq : frac d=frac (2*d)+frac (2*d) := by
    unfold frac;push_cast;field_simp;ring
  change count l i ≤ _
  rw [heq]
  have h3 : count l i-(l.length:ℚ)*frac (2*d) ≤ load (2*d) l i := le_max_left _ _
  change count l i ≤ (l.length:ℚ)*_
  linarith only [h2,h3]
end Tickets
