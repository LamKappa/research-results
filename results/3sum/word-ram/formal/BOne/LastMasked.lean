import BOne.ColCommit
import BOne.InColdStart
import BOne.EmitterContract

/- Adapted from Word3/LastMask.lean in W1 for the B1 integer design. -/

/-! In the last pass all keys remain in the input arrays. A deleted key
contributes zero, independent of the sign or multiplicity of its weight. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace BOne.Last
open Word3
open Ram Grouped Rank Carry
variable {κ p m k d h l n w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

def mask {H : Type} [DecidableEq H] {r : ℕ} (v : Fin r → ℤ)
    (tag : ℤ → H) (f : ℤ → ℤ) (s : ℤ) :=
  if Labels.collides (keys v) tag s then 0 else f s

def firstWeight (x : Instance) (D : Data ℤ p d) (P : Plan p d h l) :=
  mask x.A (P.full ∘ D.x)
def secondWeight (x : Instance) (D : Data ℤ p d) (P : Plan p d h l) :=
  mask x.B (P.full ∘ D.y)

theorem live_filtered (x : Instance) (D : Data ℤ p d) (P : Plan p d h l)
    (ha : D.left = keys x.A) (hb : D.right = keys x.B) (c : ℤ) (e : Dig p h) :
    Labels.live x (tags D P) c e =
      (D.selectedCell P c e).filter fun r =>
        Labels.collides (keys x.A) (P.full ∘ D.x) r.1 = false ∧
        Labels.collides (keys x.B) (P.full ∘ D.y) r.2 = false := by
  ext r
  rw [Labels.live_iff,Labels.mem_singles,Labels.mem_singles,Finset.mem_filter,
    Data.selectedCell,Rank.fiber,Finset.mem_filter,Data.records,mem_kept,Rank.residual,
    map_sub,map_add,sub_eq_zero,ha,hb]
  simp only [tags,Function.comp_apply]
  change ((r.1 ∈ keys x.A ∧ _) ∧ (r.2 ∈ keys x.B ∧ _) ∧
      P.high (D.x r.1) = e ∧ P.full (D.x r.1)+P.full (D.y r.2)=P.full (D.z c)) ↔
    ((((r.1 ∈ keys x.A ∧ r.2 ∈ keys x.B) ∧
      P.full (D.x r.1)+P.full (D.y r.2)=P.full (D.z c)) ∧ P.high (D.x r.1) = e) ∧ _)
  tauto

theorem masked (x : Instance) (D : Data ℤ p d) (P : Plan p d h l)
    (ha : D.left = keys x.A) (hb : D.right = keys x.B) (c : ℤ) (e : Dig p h)
    (f g : ℤ → ℤ) :
    D.weighted P c e (firstWeight x D P f) (secondWeight x D P g) =
      Word3.Zero.bilinear (Labels.live x (tags D P) c e) f g := by
  rw [live_filtered x D P ha hb,Word3.Zero.bilinear,Finset.sum_filter,Data.weighted]
  apply Finset.sum_congr rfl
  intro r _
  unfold firstWeight secondWeight mask
  cases Labels.collides (keys x.A) (P.full ∘ D.x) r.1 <;>
    cases Labels.collides (keys x.B) (P.full ∘ D.y) r.2 <;> simp

end BOne.Last
