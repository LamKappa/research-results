import BOne.ChooseTail

/-! Construct both actual maps and expose them together with the
signed shift table to a consumer. The array addresses are disjoint
throughout this same run. -/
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
variable {r : (x : X) → TailScheme p m (s x)}
    {i : (x : X) → Fin (tailRows m (s x))}
    {j : (x : X) → Rank.Index p (pointLength m (s x)) 1}

theorem tail_fast (p m : ℕ) (w : Width B s) : NatFast B (tailSpace p m s) := by
  have c := (w.left (tailBits*m)).read
  have u := work_fast p m w
  exact c.add (c.add ((NatFast.const B 1).add
    ((NatFast.const B 1).add (together_fast u u))))

omit hp in
theorem tail_space (big : 400000000 ≤ digits p) (s : X → ℕ) (x : X)
    (large : 100 ≤ level p m (s x)) :
    tailSpace p m s x ≤ 6*Join.cells p m s x := by
  have a : level p m (s x) ≤ Join.cells p m s x := Nat.le_self_pow (Nat.succ_ne_zero _) _
  have c : tailRows m (s x) ≤ Join.cells p m s x :=
    (digit_small (m:=m) (le_trans (by decide : tailBits ≤ 400000000) big) _).trans a
  dsimp only [tailSpace,jobSpace,pickSpace,twice,together,Join.work]
  omega

variable {u W L M : X → ℕ} {f : (x : X) → Fin (M x) → ℤ} (V : T.scoreData)

def Consume (T : Certificate p m J b) (B : Context X) (s W L : X → ℕ) {M : X → ℕ}
    (D : (x : X) → Seven.Data p m (s x)) (f : (x : X) → Fin (M x) → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃G : Context Y⦄ ⦃π : Y → X⦄, Embeds G B π →
    Access G (s ∘ π) (fun y => Names.gain T.g (b*s (π y))) →
    Marked G p m (s ∘ π) (fun y => T.maps (D (π y))) →
    Paid G (W ∘ π) (L ∘ π) (M:=M ∘ π) (fun y => f (π y))

theorem after_front (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (h : Readable B p m s D) (k : FrontMap B p m s (fun x => Emitter.frontOnly T (D x)))
    (large : ∀ x, 100 ≤ level p m (s x))
    (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (hw : NatFast B W) (go : Consume T B s W L D f) :
    Paid B (fun x => W x+tailSpace p m s x)
      (fun x => testCost p m s x + L x) f := by
  have r := select_tail T big hm hn h k large gain
  refine installed (d:=fun x => pointLength m (s x)) (n:=fun x => tailRows m (s x))
    (r:=fun x => selectedT T (D x)) (L:=L) r hw ?_
  intro Y E π e v
  exact go e (gain.pull e) (from_tail (h.length.pull e) (k.pull e) v)

include V in
theorem with_gain (big : 400000000 ≤ digits p)
    (h : Readable B p m s D) (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (st : ∀ x, s x = scoreBits*u x) (large : ∀ x, 100 ≤ level p m (s x)) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (hw : NatFast B W) (go : Consume T B s W L D f) :
    Paid B (fun x => W x+tailSpace p m s x+frontSpace p m s x)
      (fun x => testCost p m s x+(testCost p m s x+L x)) f := by
  have r := select_front T V big h gain st large
  refine installed (d:=fun x => frontDim m (s x)) (n:=fun x => frontRows m (s x))
    (r:=fun x => selectedF T (D x)) (L:=fun x => testCost p m s x+L x) r
    (hw.add (tail_fast p m h.length)) ?_
  intro Y E π e v
  refine after_front T (s:=s ∘ π) (D:=fun y => D (π y)) (L:=L ∘ π) big hm
    (fun _ => hn _) (h.pull e) (from_front (h.length.pull e) v) (fun _ => large _)
    (gain.pull e) (e.nat hw) ?_
  exact fun ⦃_ _ _⦄ l => go (e.chain l)

end BOne.Emitter
