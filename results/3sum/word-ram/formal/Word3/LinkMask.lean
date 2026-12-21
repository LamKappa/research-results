import Word3.LinkDirect

/-! Numbering the static and toggle subcubes. Prefix sums are taken in
the physical order of the slots, independently of any Finset.toList. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}

section
variable {r i j : ℕ}

def shiftBy (len : Fin r → ℕ) (i : Fin r) :=
  ∑ v : Fin i.val, len (Fin.castLE i.isLt.le v)

def portion (len : Fin r → ℕ) (z : ℕ) (i : Fin r) : Binary (len i) :=
  fun j => ((z / 2^(shiftBy len i+j.val) : ℕ) : ZMod 2)

theorem portions_inj (len : Fin r → ℕ) (hi : i < 2^(∑ v, len v)) (hj : j < 2^(∑ v, len v))
    (h : portion len i = portion len j) : i=j := by
  have eq : bitString (∑ v, len v) i = bitString (∑ v, len v) j := by
    funext k
    obtain ⟨⟨b,x⟩,rfl⟩ := (finSigmaFinEquiv (n:=len)).surjective k
    unfold bitString
    rw [finSigmaFinEquiv_apply]
    exact congrFun (congrFun h b) x
  exact (weightOf_bits hi).symm.trans ((congrArg weightOf eq).trans (weightOf_bits hj))

def slotsOf (P : ZMod 2 → Prop) [DecidablePred P] (g : Binary r) : Fin r → ℕ :=
  fun i => boolNat (P (g i))

def extract (P : ZMod 2 → Prop) [DecidablePred P] (g : Binary r) (z : ℕ) :
    {i : Fin r // P (g i)} → ZMod 2 :=
  fun i => ((z / 2^shiftBy (slotsOf P g) i.val : ℕ) : ZMod 2)

theorem extract_inj (P : ZMod 2 → Prop) [DecidablePred P] (g : Binary r)
    (hi : i < 2^(∑ v, slotsOf P g v)) (hj : j < 2^(∑ v, slotsOf P g v))
    (e : extract P g i = extract P g j) : i=j := by
  apply portions_inj _ hi hj
  funext a v
  have hv := v.isLt
  unfold slotsOf boolNat at hv
  have ok : P (g a) := by split at hv <;> simp_all
  have h0 : v.val < 1 := hv.trans_le (ite_eq_left ok).le
  have e' := congrFun e ⟨a,ok⟩
  simp only [portion,show v.val = 0 by omega,add_zero]
  exact e'

def staticAt (g : Binary r) (z : ℕ) : Probe.Static g := extract (·=0) g z
def toggleAt (g : Binary r) (z : ℕ) : Toggle g := extract (·≠0) g z

theorem fixed_width (g : Binary r) :
    (∑ i, slotsOf (·=0) g i) = r-Shifts.weight g := by
  have he : (∑ i, slotsOf (·=0) g i) + Shifts.weight g = r := by
    unfold Shifts.weight
    rw [←sum_add_distrib]
    have e (i : Fin r) :
        slotsOf (·=0) g i + (if g i = 0 then 0 else 1) = 1 := by
      by_cases h : g i = 0 <;> simp [slotsOf,boolNat,h]
    simp only [e,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

theorem toggle_width (g : Binary r) :
    (∑ i, slotsOf (·≠0) g i) = Shifts.weight g := by
  apply sum_congr rfl
  intro i _
  by_cases h : g i = 0 <;> simp [slotsOf,boolNat,h]

theorem staticAt_inj (g : Binary r)
    (hi : i < Fintype.card (Probe.Static g)) (hj : j < Fintype.card (Probe.Static g))
    (e : staticAt g i = staticAt g j) : i=j := by
  rw [static_count,←fixed_width] at hi hj
  exact extract_inj _ _ hi hj e

theorem toggleAt_inj (g : Binary r)
    (hi : i < Fintype.card (Toggle g)) (hj : j < Fintype.card (Toggle g))
    (e : toggleAt g i = toggleAt g j) : i=j := by
  rw [toggle_count,←toggle_width] at hi hj
  exact extract_inj _ _ hi hj e

end

end Word3.Probe.Link
