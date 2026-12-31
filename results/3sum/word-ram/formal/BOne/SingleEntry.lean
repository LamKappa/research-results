import BOne.CompactTape
import Word3.ResolveSend

/-! The control span becomes a literal after compilation. The
logical size n+K makes K available for every input length, including
length zero. The final clock proof removes this fixed enlargement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Outer
variable (A : Child κ w) (short : Bool)

structure Case (κ w : ℕ) where
  n : ℕ
  a : Single
  ok : Admissible a.input n κ w
  K : ℕ

abbrev V (κ w : ℕ) := Case κ w

def count (x : V κ w) := 4*x.a.len
def dest (x : V κ w) := x.K+count x+6
def space (x : V κ w) := dest x + A.storage Case.n Case.a x + 6

structure Ready (x : V κ w) (D : Device) (m : Store) : Prop where
  line : D.input = sourceLine short x.n x.a
  length : D.length = sourceSize short x.n
  slots : space A x ≤ D.words
  base : m 0 = x.K

def ctx : Context (V κ w) where
  n x := x.n+x.K
  first := 2
  fence := Case.K
  ready := Ready A short
  stable := fun h e => ⟨h.line,h.length,h.slots,(e _ (.inl (by decide))).trans h.base⟩

local notation "Q" => ctx A short

theorem ptr : NatFast Q Case.K := by
  refine NatFast.reg _ 0 (by decide : 0 < 2) (fun h => h.base) ⟨1,?_⟩
  intro x;rw [pow_one];change x.K ≤ x.n+x.K+2;omega

theorem n_read : NatFast Q Case.n := by
  apply (NatFast.const Q 0).port
  · intro x D m h
    rw [h.line,h.length]
    cases short <;> simp [sourceSize,sourceLine,compact,Instance.tape,inputWords]
  · refine ⟨1,fun x => ?_⟩
    rw [pow_one];change x.n ≤ x.n+x.K+2;omega

theorem len_read : NatFast Q (fun x => x.a.len) := by
  apply (NatFast.const Q 1).port
  · intro x D m h
    rw [h.line,h.length]
    cases short <;> simp [sourceSize,sourceLine,compact,Instance.tape,inputWords] <;> omega
  · exact (n_read A short).word.of_le fun x => x.ok.lengthA

theorem read {Y : Type} {E : Context Y} {π : Y → V κ w}
    (e : Embeds E Q π) {v : Y → ℤ} {i : Y → ℕ} (addr : NatFast E i)
    (data : ∀ y, i y < sourceSize short (π y).n ∧
       sourceLine short (π y).n (π y).a (i y) = v y)
    {l : ℕ} (bound : ∀ y, (v y).natAbs ≤ ((π y).n+2)^l) :
    Ram.Fast E v := by
  apply Ram.Fast.port addr
  · intro y D m r
    have a := e.ready r
    rw [a.line,a.length]
    exact data y
  · refine ⟨l,fun y => (bound y).trans (Nat.pow_le_pow_left ?_ _)⟩
    rw [e.n];exact Nat.add_le_add_right (Nat.le_add_right ..) _

theorem access : Source Q Case.n Case.a κ w := by
  refine ⟨Case.ok,n_read A short,len_read A short,?_,?_,?_⟩
  · intro Y E π e i hi
    have r : NatFast E (fun y => aSlot short (π y).n (i y).val) := by
      cases short
      · exact hi.add (.const E 4)
      · exact hi.add (.const E 2)
    exact read A short e r (fun y => raw_val short (π y).ok (i y)) (l:=κ)
      (fun y => ((π y).ok.valuesA (i y)).trans (Nat.pow_le_pow_left (Nat.le_add_right _ 2) κ))
  · intro Y E π e i hi
    have k := (e.nat (n_read A short)).add hi
    have r : NatFast E (fun y => fSlot short (π y).n (i y).val) := by
      cases short
      · exact k.add (.const E 4)
      · exact k.add (.const E 2)
    exact read A short e r (fun y => raw_f short (π y).ok (i y)) (l:=w)
      (fun y => (π y).ok.weightsA (i y))
  · intro Y E π e i hi
    have k := e.nat (n_read A short)
    have r : NatFast E (fun y => gSlot short (π y).n (i y).val) := by
      cases short
      · exact (((NatFast.const E 3).mul k).add hi).add (.const E 4)
      · exact (((NatFast.const E 2).mul k).add hi).add (.const E 2)
    exact read A short e r (fun y => raw_g short (π y).ok (i y)) (l:=w)
      (fun y => (π y).ok.weightsB (i y))

end Outer
end BOne.Single
