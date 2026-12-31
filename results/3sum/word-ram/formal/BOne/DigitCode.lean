import BOne.DigitQuery
import Word3.Linear

/-! Short-word arithmetic for the packed list. The scale and alphabet
size may vary with the data. The upper bound on the number of colours
stored at one site is fixed before the input. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace BOne.Pockets
open Word3 Word3.Ram
variable {X : Type} {E : Context X} {P W i : X → ℕ} {f : X → ℤ}

theorem nonnegative (h : Ram.Fast E f) : NatFast E (fun x => (f x).toNat) := by
  have l : Tests E (fun x => f x < 0) := h.lt (Ram.Fast.const _ 0)
  apply (Ram.Fast.ite l (Ram.Fast.const _ 0) h).change
  intro x
  change (if f x < 0 then 0 else f x) = ((f x).toNat:ℤ)
  split <;> omega

theorem gap_code (h : NatFast E W) : NatFast E (fun x => gap (W x)) :=
  ((NatFast.const _ 2).mul h).add (NatFast.const _ 2)
theorem base_code (p : NatFast E P) (h : NatFast E W) : NatFast E (fun x => base (P x) (W x)) :=
  p.mul (gap_code h)

theorem item_code (h : NatFast E W) (t : NatFast E i) (v : Ram.Fast E f) :
    NatFast E (fun x => token (W x) (i x) (f x)) :=
  (t.mul (gap_code h)).add (nonnegative ((v.add h).add (Ram.Fast.const _ 1)))

theorem digit_code (p : NatFast E P) (h : NatFast E W) (v : Ram.Fast E f)
    (hp : ∀ x, 0 < P x) (j : ℕ) :
    NatFast E (fun x => digit (base (P x) (W x)) (f x).toNat j) := by
  have b := base_code p h
  exact ((nonnegative v).div (b.pow j)).mod b (fun x => base_pos (hp x) _)

theorem get_code (p : NatFast E P) (h : NatFast E W) (v : Ram.Fast E f)
    (hp : ∀ x, 0 < P x) (j : ℕ) :
    NatFast E (fun x => (read (P x) (W x) (f x) j).1) ∧
    Ram.Fast E (fun x => (read (P x) (W x) (f x) j).2) := by
  have q := digit_code p h v hp j
  have w := gap_code h
  have b : Tests E (fun x => P x = 1) := p.eq (NatFast.const _ 1)
  have t : Tests E (fun x => digit (base (P x) (W x)) (f x).toNat j = 0) :=
    q.eq (NatFast.const _ 0)
  have u : Ram.Fast E (fun x => if j = 0 then f x else 0) := by
    by_cases e : j = 0
    · simpa only [e,↓reduceIte] using v
    simpa only [e,↓reduceIte] using (Ram.Fast.const E 0)
  have a := q.mod w (fun _ => gap_pos _)
  have a' := Ram.Fast.ite t (Ram.Fast.const E 0)
    ((Ram.Fast.sub a h).sub (Ram.Fast.const E 1))
  obtain ⟨d,s⟩ := And.intro (NatFast.ite b (NatFast.const _ 0) (q.div w))
    (Ram.Fast.ite b u a')
  constructor
  · apply d.change
    intro x
    unfold read color
    split <;> rfl
  · apply s.change
    intro x
    unfold read weight
    split <;> rfl

end BOne.Pockets
