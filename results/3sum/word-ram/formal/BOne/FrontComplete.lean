import BOne.ChooseFront
import BOne.GainCost

/-! The whole front selection including evaluation of the gain
table. This bound is independent of the low-rank decomposition
used by the later weighted computation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
open BOne.Screen BOne.Flag
variable {J b : ℕ} (T : Certificate p m J b)
    {t : X → ℕ}
open BOne.MenuCode
variable {r : (x : X) → Scheme p m (s x)}
    {i : (x : X) → Fin (frontRows m (s x))}
    {j : (x : X) → choices p m (s x)}
    {u : X → ℕ} (V : T.scoreData)

omit hp in
theorem digit_small {a : ℕ} (h : a ≤ digits p) (n : ℕ) :
    a*m*n ≤ level p m n := by
  have h₁ : a*m*n ≤ Seven.length p m*n :=
    Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right m h).trans_eq (Nat.mul_comm ..))
  exact h₁.trans Nat.lt_two_pow_self.le

theorem sublevel (p m n : ℕ) :
    level p m n ≤ level p m n ^ (memBits+1) :=
  Nat.le_self_pow (Nat.succ_ne_zero _) _

omit hp in
theorem front_space (big : 400000000 ≤ digits p) (s : X → ℕ) (x : X)
    (large : 100 ≤ level p m (s x)) :
    frontSpace p m s x ≤ 13 * testSpace p m s x := by
  have t : frontRows m (s x) ≤ testSpace p m s x :=
    (digit_small (m:=m) (le_trans (by decide : colorBits ≤ 400000000) big) _).trans (sublevel ..)
  have y : 100 ≤ testSpace p m s x := large.trans (sublevel ..)
  dsimp only [frontSpace,jobSpace,five,triple,twice,together,pickSpace]
  omega

theorem front_fast (p m : ℕ) (w : Width B s) : NatFast B (frontSpace p m s) := by
  have n := (w.left (colorBits*m)).read
  have q := space_fast p m w
  have d := together_fast q q
  have f := together_fast d (together_fast q d)
  exact n.add (n.add ((NatFast.const B 1).add ((NatFast.const B 1).add f)))

include V in
theorem complete (big : 400000000 ≤ digits p) (h : Readable B p m s D)
    (st : ∀ x, s x = scoreBits*u x) (large : ∀ x, 100 ≤ level p m (s x)) :
    Paid B (fun x => 14*testSpace p m s x) (testCost p m s)
      (M:=fun x => frontRows m (s x)) (fun x => MenuCode.table (selectedF T (D x))) := by
  have step : Paid B (fun x => frontSpace p m s x+testSpace p m s x)
      (fun x => testCost p m s x+testCost p m s x)
      (M:=fun x => frontRows m (s x)) (fun x => MenuCode.table (selectedF T (D x))) := by
    refine (gains T h.length large).use Fintype.card_pos h.length (L:=testCost p m s)
      (front_fast p m h.length) ?_
    intro Y G π e g
    exact select_front T (s:=s ∘ π) (u:=u ∘ π) V big (h.pull e) g
      (fun _ => st _) (fun _ => large _)
  refine (step.factor (L:=testCost p m s) 2 (fun _ => (two_mul _).symm.le)).enlarge
    ?_ (fun _ => le_rfl)
  intro x
  have := front_space (p:=p) (m:=m) big s x (large x)
  omega

end BOne.Emitter
