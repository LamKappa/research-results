import Word3.LinkLocations

/-! Read all three packed projection segments at a specified original
position. The menu test prepends one residue from the actual projection
matrix. The starting score uses the stored tail unchanged. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}
variable {Y : Type} {E : Context Y} {π : Y → Task p m W} {a f : Y → ℕ}

variable {pos : (y : Y) → Fin (π y).J.total} (e : Embeds E (ctx b W) π)
    (atPos : NatFast E (fun y => (pos y).val))
include e atPos

theorem high_pack :
    NatFast E (fun y => (π y).J.HCode ((π y).Z b).1 (pos y)) := by
  apply fetch e ((e.nat (prefixAt b W)).add atPos)
  · intro y
    have := (π y).areas
    have := (pos y).isLt
    unfold Job.static;omega
  · exact fun _ _ h => h.1.labels.high _
  · exact (((high_width b W).pull e).capacity p).word.of_le (fun _ =>
      (Rank.Packed.pack_lt _).le)

theorem band_pack :
    NatFast E (fun y => (π y).J.DCode (π y).l (π y).v ((π y).Z b).1 (pos y)) := by
  apply fetch e ((e.nat (bandAt b W)).add atPos)
  · intro y
    have := (π y).areas
    have := (pos y).isLt
    unfold Job.static;omega
  · exact fun _ _ h => h.1.labels.middle _
  · exact (((middle_width b W).pull e).capacity p).word.of_le fun _ => (Rank.Packed.pack_lt _).le

theorem tail_pack :
    NatFast E (fun y => (π y).J.TCode (π y).l (π y).v ((π y).Z b).1 (pos y)) := by
  apply fetch e ((e.nat (tailAt b W)).add atPos)
  · intro y
    have := (π y).areas
    have := (pos y).isLt
    unfold Job.static;omega
  · exact fun _ _ h => h.1.labels.tail _
  · exact (((tail_read b W).pull e).capacity p).word.of_le fun _ => (Rank.Packed.pack_lt _).le

theorem residue :
    NatFast E (fun y => ((π y).row ((π y).J.all (pos y))).val) := by
  have addr := ((e.nat (projectionAt b W)).add
    ((e.nat (trial_index b W)).mul (e.nat (stride b W)))).add atPos
  apply fetch e addr
  · intro y
    have := (π y).areas
    have := (pos y).isLt
    have upper := Nat.mul_le_mul_right (π y).J.total (π y).menu
    rw [Nat.succ_mul] at upper
    unfold Job.static;omega
  · exact fun y _ h => h.1.fixed.projections.projections ⟨(π y).j,(π y).menu⟩ (pos y)
  · exact (Bound.const E.n p).of_le fun _ => (ZMod.val_lt _).le

theorem current :
    NatFast E (fun y => Rank.Packed.pack
      (step b (π y).a (π y).J.D (π y).v ((π y).J.all (pos y)))) := by
  apply (tail_pack e atPos).change
  intro y
  unfold Job.TCode
  rw [(π y).tail_eq]

theorem tail_value (next : Bool) :
    NatFast E (fun y => Rank.Packed.pack ((π y).result b next ((π y).J.all (pos y)))) := by
  cases next
  · exact current e atPos
  · apply (((residue e atPos).mul (((tail_read b W).pull e).capacity p)).add
      (current e atPos)).change
    intro y
    exact (Rank.Partition.prepend_pack (step b (π y).a (π y).J.D (π y).v)
      (π y).row ((π y).J.all (pos y))).symm

end Task
end Word3.Probe.Link.Launch
