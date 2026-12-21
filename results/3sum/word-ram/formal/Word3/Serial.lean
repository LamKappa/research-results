import Word3.OrbitInterface
import Mathlib.Data.Fintype.EquivFin

/-! Numbering a representative separately for each shared header.
The sizes are block constants and the table is independent of all
input lists, carry patterns, shift candidates and projected data. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Orbit
open Finset
open scoped Classical

abbrev Label (k : ℕ) := ShiftBits k × Tag k

variable {G T H A B : Type} [Fintype G] [Fintype T] [Fintype H] [Fintype A] [Fintype B]
variable [DecidableEq G] [DecidableEq T] [DecidableEq H] [DecidableEq A] [DecidableEq B]
variable [AddCommGroup T] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]
variable {k : ℕ}

def stemSet (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] (b : Block G T H A B k) (h : H) :=
  reps p b.common b.design.1 (capacity H A B) h

structure Serial (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] (b : Block G T H A B k) where
  ix : H → Word G → Fin (repMax p k)
  inj : ∀ h, Set.InjOn (ix h) ↑(stemSet p b h)

variable {b : Block G T H A B k}

theorem serial_exists (hb : Certified p b) : Nonempty (Serial p b) := by
  have emb (h : H) : Nonempty (↥(stemSet p b h) ↪ Fin (repMax p k)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hb.reps_bound h)
  let f := fun h => (emb h).some
  have hrep : 0 < repMax p k := by
    unfold repMax
    have h := (Fact.out : Nat.Prime p).pos
    positivity
  refine ⟨⟨fun h w => if hw : w ∈ stemSet p b h then f h ⟨w,hw⟩ else ⟨0,hrep⟩,?_⟩⟩
  intro h w hw v hv he
  change w ∈ stemSet p b h at hw
  change v ∈ stemSet p b h at hv
  simp only [hw,hv,↓reduceDIte] at he
  exact congrArg Subtype.val ((f h).injective he)

def headOf (p : ℕ) [Fact p.Prime] [Module (ZMod p) H]
    (b : Block G T H A B k) (z : Mark G k) := header p b.common z.2

def label (b : Block G T H A B k) (z : Mark G k) : Label k :=
  (number b.design.1 z.2,z.1)

def serial (L : Serial p b) (z : Mark G k) :=
  L.ix (headOf p b z) (rep b.design.1 z.2)

def key (L : Serial p b) (z : Mark G k) := (headOf p b z, serial L z, label b z)

omit [Fintype T] [AddCommGroup T] [DecidableEq T] [DecidableEq A] [DecidableEq B] in
theorem serial_inj (L : Serial p b) {z z' : Mark G k}
    (hz : provider p b z) (hz' : provider p b z') (he : key L z = key L z') : z = z' := by
  obtain ⟨hh,hs,hy,ht⟩ : headOf p b z = headOf p b z' ∧ serial L z = serial L z' ∧
      number b.design.1 z.2 = number b.design.1 z'.2 ∧ z.1 = z'.1 := by
    simpa only [key,label,Prod.mk.injEq] using he
  have m1 : rep b.design.1 z.2 ∈ stemSet p b (headOf p b z) :=
    rep_mem p hz.2.1 hz.2.2
  have m2 : rep b.design.1 z'.2 ∈ stemSet p b (headOf p b z') :=
    rep_mem p hz'.2.1 hz'.2.2
  unfold serial at hs
  rw [hh] at m1 hs
  have eq := L.inj _ m1 m2 hs
  exact Prod.ext ht (by rw [← address b.design.1 z.2,hy,eq,address])

end Word3.Orbit
