import RP.Tempo.Lower
import RP.Tempo.BitMenu
namespace Tempo.Stack
open Bin Cell
/-- Account once more for input and output transfers in addition to
all executed stack, conditional and loop instructions. -/
def Complete (p : Cmd) (x y : Tape) (t : ℕ) :=
  ∃ n,Run p (bare x) (bare y) n ∧ x.length+n+y.length ≤ t

theorem more {p x y m n} (h : Complete p x y m) (hm : m≤n) :
    Complete p x y n := by
  obtain ⟨t,he,ht⟩ := h
  exact ⟨t,he,ht.trans hm⟩

theorem stack_transfer (f : Code) (x : Cell) :
    Complete (lower f) x.wire (f.run x).1.wire ((factor f+2)*(f.run x).2) := by
  obtain ⟨n,hn,he⟩ := on_bits f x
  refine ⟨n,hn,?_⟩
  rw [Nat.add_mul]
  have := charge_in f x
  have := charge_out f x
  omega

def encode (w : Word) := (Bin.enc w).wire

theorem bit_simulation {I : Type} {x y : I → Word} (h : Fast .limbs x y) :
    ∃ p : Cmd, ∃ e : ℕ, ∀ i,
      Complete p (encode (x i)) (encode (y i)) ((Scale.limbs.size (x i)+2)^e) := by
  obtain ⟨c,k,hc⟩ := Bin.compiled h
  let s := fun i => Scale.limbs.size (x i)
  have hl := ((Small.refl s).add (Small.const _ 2)).pow k
  obtain ⟨e,he⟩ := (Small.const s (factor c+2)).mul hl
  refine ⟨lower c,e,fun i => ?_⟩
  have h₁ := stack_transfer c (Bin.enc (x i))
  rw [(hc i).1] at h₁
  exact more h₁ ((Nat.mul_le_mul_left _ (hc i).2).trans (he i))

theorem single_output {p x y z m n} (h : Complete p x y m) (h' : Complete p x z n) :
    y=z := by
  obtain ⟨_,a,_⟩ := h
  obtain ⟨_,b,_⟩ := h'
  exact congrArg Store.a (a.unique b).1

end Tempo.Stack

namespace Tempo.Matrix.Input
open QCode Tickets Finset Stack

theorem all_tables (k d : ℕ) :
    ∃ c : Cmd, ∃ e : ℕ, ∀ a : Input,
      Complete c a.physical (a.emitted (result k d a)) ((a.n+a.d+2)^e) := by
  obtain ⟨p,k',hp⟩ := bit_simulation (display .limbs rows entry k d).use
  have hv := initial_small.mono (g:=fun a => Scale.limbs.size a.supply)
    (fun a => a.substance .limbs)
  obtain ⟨e,he⟩ := (hv.add (Small.const _ 2)).pow k'
  exact ⟨p,e,fun a => more (hp a) (he a)⟩

theorem exact_decoder {a : Input} {p : Cmd} {t u : ℕ}
    {L M : List (Page (Fin a.n) (Fin a.d))}
    (h : Complete p a.physical (a.emitted L) t)
    (g : Complete p a.physical (a.emitted M) u) : L=M :=
  a.faithful (Stack.single_output h g)

/-- The same finite deterministic program and exponent are chosen
before any input. Its only operations are single-bit stack instructions,
a finite control, and loops controlled by top bits or stack emptiness.
The delivered pages are the exact menu of the named-column algorithm. -/
theorem simultaneous (k : ℕ) {δ : ℚ} (hδ : 0<δ) :
    ∃ d : ℕ, ∃ p : Cmd, ∃ e : ℕ, 0<d ∧ (1:ℚ)/d ≤ δ ∧
      ∀ a : Input, a.Promised k →
       ∃ L : List (Page (Fin a.n) (Fin a.d)),
         Complete p a.physical (a.emitted L) ((a.n+a.d+2)^e) ∧
         Complete p a.physical (a.emitted L) ((a.physical.length+2)^e) ∧
         L=result k d a ∧ a.Valid k d L ∧
         ∀ i,lost L i ≤ δ*L.length := by
  obtain ⟨d,h1,h2⟩ := error_choice δ hδ
  obtain ⟨p,e,he⟩ := all_tables k d
  refine ⟨d,p,e,h1,h2,fun a hp => ⟨_,he a,more (he a)
    (Nat.pow_le_pow_left (Nat.add_le_add_right a.input_lower 2) e),
    rfl,a.valid hp h1,?_⟩⟩
  intro i
  apply ((a.valid hp h1).2.1 i).trans
  rw [div_eq_mul_one_div,mul_comm δ]
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
end Tempo.Matrix.Input
