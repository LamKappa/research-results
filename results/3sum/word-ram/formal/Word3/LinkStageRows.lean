import Word3.LinkStageData

/-! Directly read the currently deployed H, D and tail words. The
physical first coordinate is unpacked before appending the zero suffix,
including the cases of no high digits or no middle digits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {U : ℕ}
variable {κ k : ℕ} {T : Routes.Kit κ p m k}

namespace Stage
variable {x : Stage T W U} {D : Device} {mem : Store} {Y : Type}
  {E : Context Y} {π : Y → Stage T W U} {a f : Y → ℕ}

def symbol (x : Stage T W U) :=
  labelOf (packed (split p m x.a) (Pad.expanded x.plan x.high x.middle))
    (Rank.tailMap x.l x.t x.plan)

section
variable {pos : (y : Y) → Fin (π y).J.total} (e : Embeds E (ctx T W U) π)
    (atPos : NatFast E (fun y => (pos y).val))
include e atPos

theorem high_pack : NatFast E (fun y => (π y).J.HCode (π y).plan (pos y)) := by
  apply fetch e ((e.nat (prefixAt T W U)).add atPos)
  · intro y
    have := (π y).areas
    have := (pos y).isLt
    left
    unfold Job.static;omega
  · exact fun _ _ h => h.labels.high _
  · exact (((shortH T W U).pull e).capacity p).word.of_le fun _ => (Rank.Packed.pack_lt _).le

theorem mid_pack :
    NatFast E (fun y => (π y).J.DCode (π y).l (π y).t (π y).plan (pos y)) := by
  apply fetch e ((e.nat (bandAt T W U)).add atPos)
  · intro y
    have := (π y).areas
    have := (pos y).isLt
    left
    unfold Job.static;omega
  · exact fun _ _ h => h.labels.middle _
  · exact (((shortD T W U).pull e).capacity p).word.of_le fun _ => (Rank.Packed.pack_lt _).le

theorem tail_pack :
    NatFast E (fun y => (π y).J.TCode (π y).l (π y).t (π y).plan (pos y)) := by
  apply fetch e ((e.nat (tailAt T W U)).add atPos)
  · intro y
    have := (π y).areas
    have := (pos y).isLt
    left
    unfold Job.static;omega
  · exact fun _ _ h => h.labels.tail _
  · exact (((tail_read T W U).pull e).capacity p).word.of_le fun _ => (Rank.Packed.pack_lt _).le

theorem labels :
    FieldReads E (p:=p) (k:=25*m) (a:=fun y => (π y).a)
      (d:=fun y => directRows p m (π y).a) (v:=fun y => (π y).t)
      (fun y => (π y).symbol ((π y).J.all (pos y))) := by
  have hw := (width T W U).pull e
  have hu := (shortH T W U).pull e
  have hl := (shortD T W U).pull e
  have high := high_pack e atPos
  have mid := mid_pack e atPos
  have tail := tail_pack e atPos
  unfold Job.HCode at high
  unfold Job.DCode at mid
  unfold Job.TCode at tail
  have hd := Pad.series hu ((high_width T W U).pull e)
    (fun y => (π y).high) (projection hu high)
  have hm := Pad.series hl ((mid_width T W U).pull e)
    (fun y => (π y).middle) (projection hl mid)
  exact ⟨read_direct (m:=m) (count:=fun y => (π y).a) hd,
    read_full (m:=m) hw hd,read_band (m:=m) (count:=fun y => (π y).a) hm,
    projection ((tail_read T W U).pull e) tail⟩

end
end Stage
end Word3.Probe.Link.Launch
