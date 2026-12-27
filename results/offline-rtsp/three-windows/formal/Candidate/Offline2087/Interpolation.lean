import Candidate.Offline2087.Branch
namespace Offline2087.Price
open Offline2087.Tail (g p q cov high rentAt)

/-- Equation (9) is used only at one continuously optimal choice. All
upper bounds on rounded values will be taken at the *same* seed. -/
def loss := (3*g)*(3*q+p)/(4*30*30)

theorem transfer_loss (i k l : Nat) (take : Choice) {e : Law} {X Y : Column}
    (hx : Agrees e X) (hy : Agrees e Y) :
    term9 i k l take (values X) (values Y) ≤
      e.mean (fun s => term9 i k l take (roll X s) (roll Y s)) + loss := by
  have w := late_signal i hx hy
  have v := late_cap i X Y
  have one := factor_loss (rolls hx k) (positive_signal i k take hx hy) w v
  have two := factor_loss (rolls hy l) (positive_signal i l (flip take) hy hx) w v
  have t := Rat.mul_le_mul_of_nonneg_left (width_pair i k l take)
    (show 0 ≤ changeCap by decide +kernel)
  have ar : changeCap*(2*(3*g)/30) = 8*loss := by decide +kernel
  have m := w.identity
  have div (f : Sample) : e.mean (fun s => f s/2) = e.mean f / 2 := by
    rw [e.same (g:=fun s => f s*(1/2)) (fun _ => by grind),e.right];grind
  unfold term9
  rw [e.add,e.sub,e.const,m,div,e.add]
  grind

theorem quote_loss (i k l : Nat) {e : Law} {X Y : Column}
    (hx : Agrees e X) (hy : Agrees e Y) :
    quote i k l (values X) (values Y) ≤
      e.mean (fun s => quote i k l (roll X s) (roll Y s)) + loss := by
  let a := selectWinner i k l (values X) (values Y)
  have f := transfer_loss i k l a hx hy
  have m := e.mono (fun s => fixed_lower i k l a (roll X s) (roll Y s))
  have y : term9 i k l a (values X) (values Y) = quote i k l (values X) (values Y) :=
    fixed_exact ..
  rw [y] at f
  grind

theorem discount_loss (i mode : Nat) : discount i mode*loss ≤ cov := by
  have h := Rat.mul_le_mul_of_nonneg_right (discount_range i mode).2
    (show 0 ≤ loss by decide +kernel)
  exact Rat.le_trans h (show high*loss ≤ cov by decide +kernel)

theorem interpolate_all (i k l mode : Nat) (X Y : Column)
    (safe : ∀ s, discount i mode*quote i k l (roll X s) (roll Y s) ≤
      rentAt i + (tabPrice i (roundCol X s)+tabPrice i (roundCol Y s))/2) :
    discount i mode * quote i k l (values X) (values Y) ≤
      rentAt i + (dPrice i X+dPrice i Y)/2 + cov := by
  obtain ⟨e,hx,hy⟩ := common X Y
  have f := Rat.mul_le_mul_of_nonneg_left (quote_loss i k l hx hy)
    (Rat.le_of_lt (discount_range i mode).1)
  have z := discount_loss i mode
  have div (f : Sample) : e.mean (fun s => f s/2) = e.mean f / 2 := by
    rw [e.same (g:=fun s => f s*(1/2)) (fun _ => by grind),e.right];grind
  have h := e.mono safe
  rw [e.scale,e.add,e.const,div,e.add,tab_mean hx,tab_mean hy] at h
  grind

end Offline2087.Price
