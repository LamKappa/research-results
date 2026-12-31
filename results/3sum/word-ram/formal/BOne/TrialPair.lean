import BOne.TrialBanks
import BOne.ViewRead

/-! Combine the two evaluation banks. The compact product is
read pointwise during each output-prefix dot product. -/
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

def sourceSpace (p m : ℕ) [Fact p.Prime] (s : X → ℕ) :=
  panel 3 (Highs p m) s (scoreWidth p m s)
def sourceTime (p m : ℕ) [Fact p.Prime] (s : X → ℕ) :=
  span (Highs p m) s (scoreWidth p m s)

theorem source_fast (p m : ℕ) [Fact p.Prime] (w : Width B s) :
    NatFast B (sourceSpace p m s) :=
  (NatFast.const _ 4).mul ((w.capacity (Highs p m)).mul (w.capacity (Freq p m)))

variable (L : Integral (kernelForScore p m))

def factors (L : Integral (kernelForScore p m)) (D : (x : X) → Seven.Data p m (s x))
    (P : (x : X) → Certificate.Dye p m (s x)) (t : X → ℕ) (x : X) :=
  Score.intScalar L (D x) (P x) (frontClip p m (s x) (t x))

theorem read_factors
    (a : BiRead B s s (fun x => Score.intLeft L (D x) (P x) (frontClip p m (s x) (t x))))
    (b : BiRead B s s (fun x => Score.intRight L (D x) (P x) (frontClip p m (s x) (t x)))) :
    Access B s (factors L D P t) := by
  intro Y G π e i hi
  exact (a e _ _ (hi.map fun z => z.1.1) (hi.map Prod.snd)).mul
    (b e _ _ (hi.map fun z => z.1.2) (hi.map Prod.snd))

theorem from_pair {W R N : X → ℕ} {out : (x : X) → Fin (N x) → ℤ}
    (h : Readable B p m s D) (k : FrontMap B p m s P) (w : NatFast B t)
    (hw : NatFast B W)
    (go : ∀ ⦃Y : Type⦄ ⦃G : Context Y⦄ ⦃π : Y → X⦄, Embeds G B π →
      Access G (s ∘ π) (fun y => factors L D P t (π y)) →
      Paid G (W ∘ π) (R ∘ π) (M:=N ∘ π) (fun y => out (π y))) :
    Paid B (fun x => W x+sourceSpace p m s x+sourceSpace p m s x)
      (fun x => sourceTime p m s x+(sourceTime p m s x+R x)) out := by
  obtain ⟨left,_⟩ := for_trial L h k w
  have n := h.length
  refine left.use Fintype.card_pos (width_pos p m) n n
    (W:=fun x => W x+sourceSpace p m s x) (L:=fun x => sourceTime p m s x+R x)
    (hw.add (source_fast p m n)) ?_
  intro Y G π e a
  have right := (for_trial L (h.pull e) (k.pull e) (e.nat w)).2
  refine right.use Fintype.card_pos (width_pos p m) (n.pull e) (n.pull e)
    (W:=W ∘ π) (L:=R ∘ π) (e.nat hw) ?_
  intro Z H ρ j b
  exact go (e.chain j) (read_factors (s:=fun z => s (π (ρ z))) L
    (D:=fun z => D (π (ρ z))) (P:=fun z => P (π (ρ z))) (t:=fun z => t (π (ρ z))) (a.pull j) b)

end BOne.Emitter
