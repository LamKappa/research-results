import BOne.GridTheorem
import BOne.Acute

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! The conclusion ranges over all sufficiently large primes, then
all sufficiently large block multiples. A single stride and program
for each word bound work for all legal repetitions and all arrays. -/
open Filter

theorem far (B L : ℕ) : ∀ᶠ p : ℕ in atTop, 4*B < p ∧ L ≤ digits p := by
  filter_upwards [eventually_ge_atTop (4*B+1+2^L)] with p hp
  have h1 : 2^L ≤ 2^digits p := (by omega : 2^L ≤ p).trans (Nat.le_pow_clog (by decide) _)
  exact ⟨(Nat.le_add_right (4*B+1) _).trans hp,(Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h1⟩

def General :=
  ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ᶠ m : ℕ in atTop, Solves p m

theorem general (h : AcuteBound) : General := by
  filter_upwards [far (Size.fixedBase 1) 1000000000] with p hp
  intro f
  obtain ⟨_,_,_,hj,hs,hr⟩ := Size.constants
  filter_upwards [eventually_certified (p:=p) (le_trans (by decide) hp.2)
    (lt_of_lt_of_le (by decide) hj) hs hr,eventually_ge_atTop 1] with m hm h0
  let T : Size.Parameters 1 p m Size.flagSize Size.truncation :=
    ⟨by decide,hp.2,hp.1,h0,hj,hm.some⟩
  obtain ⟨A⟩ := T.plan (h.specialize T.design T.group)
  exact of_plan A

theorem realized (h : General) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m : ℕ, 0 < m ∧ Solves p m := by
  obtain ⟨P,hP⟩ := eventually_atTop.1 h
  obtain ⟨p,hp,h'⟩ := Nat.exists_infinite_primes P
  have h0 := @hP p hp ⟨h'⟩
  obtain ⟨m,hs,hm⟩ := (h0.and (eventually_gt_atTop 0)).exists
  exact ⟨p,⟨h'⟩,m,hm,hs⟩

end BOne.GridLemma
