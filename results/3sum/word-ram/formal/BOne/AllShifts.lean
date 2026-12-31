import BOne.SelectedMaps

/-! Cumulative cost up to and including a user of the live maps.
The gain table is built once and stays resident through this call. -/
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

variable {u W L M : X → ℕ} {f : (x : X) → Fin (M x) → ℤ} (V : T.scoreData)
include V in
theorem with_maps (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (h : Readable B p m s D)
    (st : ∀ x, s x = scoreBits*u x) (large : ∀ x, 100 ≤ level p m (s x))
    (hw : NatFast B W) (fee : ∀ x, testCost p m s x ≤ L x)
    (go : Consume T B s W L D f) :
    Paid B (fun x => W x+20*Join.cells p m s x) L f := by
  let t := testCost p m s
  let z := testSpace p m s
  let span := fun x => W x+tailSpace p m s x+frontSpace p m s x
  have run : Paid B (fun x => span x+z x) (fun x => t x+(t x+(t x+L x))) f := by
    have a := gains T h.length large
    have v : NatFast B span := (hw.add (tail_fast p m h.length)).add (front_fast p m h.length)
    refine a.use Fintype.card_pos h.length (L:=fun x => t x+(t x+L x)) v ?_
    intro Y G π e read
    refine with_gain T (s:=s ∘ π) (D:=fun y => D (π y)) (u:=u ∘ π) (L:=L ∘ π) V
      big (h.pull e) read (fun _ => st _) (fun _ => large _) hm (fun _ => hn _) (e.nat hw) ?_
    exact fun ⦃_ _ _⦄ l => go (e.chain l)
  refine (run.factor (L:=L) 4 ?_).enlarge ?_ (fun _ => le_rfl)
  · intro x
    have a : t x ≤ L x := fee x
    omega
  · intro x
    have a : z x ≤ Join.cells p m s x :=
      Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2)) (Nat.le_succ _)
    have l : frontSpace p m s x ≤ 13*z x := front_space big s x (large x)
    have r := tail_space (p:=p) (m:=m) big s x (large x)
    unfold span
    omega

end BOne.Emitter
