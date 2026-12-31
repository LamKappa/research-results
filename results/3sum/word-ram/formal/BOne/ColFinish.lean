import BOne.ColMounted

/- Adapted from Word3/ColumnFinish.lean, W1. B1 parameter and address specialization. -/

/-!
Top-level RAM compiler interface for terminal readback. The time unit is
one per original target and high label, with the polynomial in bit width
carried by Does. No header, local pointer or target digit is preinstalled.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram

variable {X : Type} {C : Context X} {I : X → Instance} {B ptr col out : X → ℕ}
    {κ p m a g : ℕ} [Fact p.Prime] {kit : BOne.Setup.Rig κ p m a}
    {q : (x : X) → Carry.Pattern (BOne.Dims.internal κ (C.n x))}
    {rep : (x : X) → Fin (I x).c → Fin (I x).c}

def Answers (C : Context X) (kit : BOne.Setup.Rig κ p m a) (I : X → Instance)
    (q : (x : X) → Carry.Pattern (BOne.Dims.internal κ (C.n x))) (B out : X → ℕ) : Goal X :=
  fun x _ r y => Decoded kit (I x) (C.n x) (q x) (out x) y ∧
    Preserves C B out x (dim κ (C.n x)) (capacity p) (size (I x) p m a (C.n x)) r y

theorem read (hr : Raw C I κ g) (hl : ∀ x, BOne.Dims.cutoff κ p m a ≤ C.n x)
    (he : ∀ x, Reps (I x) (rep x))
    (hb : NatFast C B) (hp : NatFast C ptr) (hc : NatFast C col) (ho : NatFast C out)
    (hq : NatFast C (fun x => carryWord (q x)))
    (h : PlanReady C kit I q rep B ptr col out)
    (free : ∀ {x D r u}, C.ready x D r → Keep r u (B x+9) (B x+9+6) → C.ready x D u) :
    Does C (fun x => 6 + size (I x) p m a (C.n x)) (Answers C kit I q B out) := by
  let F := fun x => fields κ p m a (C.n x) (B x) (ptr x) (col x) (out x) (carryWord (q x))
  have hv : Fill.Free C (fun x => B x+9) (fun _ => 6) := by
    refine ⟨?_,free⟩
    intro x D m hs
    obtain ⟨lo,hp⟩ := h hs
    have := hp.place.low
    exact ⟨by omega,by omega⟩
  have hw : Fill.Local C (fun _ => 6) F := headerLocal hr.insideBOne.read
    (hp.sub hb) (high_width kit.cfg hr).read (hc.sub hb) (ho.sub hb) hq
  have h₁ := Fill.start hv (hb.add (NatFast.const C 9)) (NatFast.const C 6) hw
  let E := mounted C B F (fun hs => (h hs).1)
  have hsub : Embeds E C id := ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩
  have hr' : Raw E I κ g := hr.pull hsub
  have h₂ := read_mounted (C:=E) (B:=B) (kit:=kit) (q:=q) (ptr:=ptr) (col:=col) (out:=out)
    hr' hl he (hsub.nat hb) (fun hs => h hs.1) (fun hs => hs.2)
  refine h₁.seq h₂ (fun _ => rfl) (fun _ => rfl)
    (fun _ hs => ⟨hs.1,hs.2.2⟩) ?_
  intro x D r u y hs ht hz
  have he : B x ≤ out x := (Nat.le_add_right _ _).trans (h hs).2.place.out_start
  exact ⟨decoded_at he hz.1.1,After.frame (I:=I) (q:=q) (B:=B) (out:=out) rfl he
    hz.1 hz.2 ht.2.1⟩

end BOne.Bins
