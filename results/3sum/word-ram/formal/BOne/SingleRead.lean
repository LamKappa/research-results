import BOne.ChildTape
import BOne.OneList

/-! Read access for the unexpanded values and the two roles of
the weight function. The length and every original index are kept. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n : X → ℕ} {a : X → Single} 

structure Source (C : Context X) (n : X → ℕ) (a : X → Single) (κ w : ℕ) : Prop where
  valid : ∀ x, Admissible (a x).input (n x) κ w
  size : NatFast C n
  length : NatFast C (fun x => (a x).len)
  value : Fill.Local C (fun x => (a x).len) (fun x => (a x).val)
  f : Fill.Local C (fun x => (a x).len) (fun x => (a x).f)
  g : Fill.Local C (fun x => (a x).len) (fun x => (a x).g)

theorem Source.pull (h : Source C n a κ w) (e : Embeds E C π) :
    Source E (n ∘ π) (a ∘ π) κ w :=
  ⟨fun _ => h.valid _,e.nat h.size,e.nat h.length,fun i => h.value (e.chain i),
    fun i => h.f (e.chain i),fun i => h.g (e.chain i)⟩

theorem Source.basic (h : Source C n a κ w) : Child.Source C n (fun x => (a x).input) := by
  refine ⟨h.size,h.length,h.length,h.length,h.value,h.value,?_,h.f,h.g⟩
  intro Y E π e i hi
  exact ((Ram.Fast.const E 0).sub (h.value e i hi)).change fun _ => zero_sub _

theorem Source.width (h : Source C n a κ w) : Width C (fun x => Single.width (n x)) := by
  have b := Width.log (h.size.add (.const C 2)) (by decide : 2 ≤ 2)
  simpa only [Single.width,Nat.log2_eq_log_two] using b.add (.const C 1)

theorem bit {v i : X → ℕ} (h : NatFast C v) (b : NatFast C i) (w : LogCount C.n i) :
    Static C (fun x => (v x).testBit (i x)) := by
  have s : Tests C (fun x => v x / 2^i x % 2 = 1) :=
    (h.fixedDigit b w 2 (by decide)).eq (.const C 1)
  exact (Static.ite s (.const C true) (.const C false)).change
    fun x => by simp only [Nat.testBit_eq_decide_div_mod_eq];split <;> simp_all

theorem color {l : X → ℕ} {j : (x : X) → Fin (l x)}
    (w : Width C (fun x => Single.width (n x)))
    {r : (x : X) → Fin (Single.width (n x)) × Fin (Single.width (n x))}
    (u : NatFast C (fun x => (r x).1.val)) (v : NatFast C (fun x => (r x).2.val))
    (h : NatFast C (fun x => (j x).val)) :
    Static C (fun x => tone (r x) (j x)) :=
  (bit h u (w.short.of_le fun _ => (r _).1.isLt.le)).pair
    (bit h v (w.short.of_le fun _ => (r _).2.isLt.le))

end BOne.Single
