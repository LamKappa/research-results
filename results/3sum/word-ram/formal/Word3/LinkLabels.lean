import Word3.LinkVector

/-! Reindex the packed projection fields into direct and fixed block
axes. This also proves the reverse little-endian column numbering used
by the correction buffer. -/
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

def fields (b : Orbit.Fixed p (25*m)) (x : Task p m W) (next : Bool)
    (u : Rank.Dig p x.J.dim) :=
  labelOf (Axes.base p m x.a x.J.D) (x.result b next) u

theorem read_fields (e : Embeds E (ctx b W) π)
    {pos : (y : Y) → Fin (π y).J.total} (atPos : NatFast E (fun y => (pos y).val))
    (next : Bool) :
    FieldReads E (p:=p) (k:=25*m) (a:=fun y => (π y).a)
      (d:=fun y => directRows p m (π y).a) (v:=fun y => (π y).length next)
      (fun y => fields b (π y) next ((π y).J.all (pos y))) := by
  have hh : NatFast E (fun y => Rank.Packed.pack
      ((π y).old.high ((π y).J.all (pos y)))) := by
    apply (high_pack e atPos).change
    intro y
    unfold Job.HCode
    rw [(π y).high_eq]
  have hm : NatFast E (fun y => Rank.Packed.pack
      ((π y).old.low ((π y).J.all (pos y)))) := by
    apply (band_pack e atPos).change
    intro y
    unfold Job.DCode
    rw [(π y).band_eq]
  have a' := (width b W).pull e
  have hd := projection ((high_width b W).pull e) hh
  have hb := projection ((middle_width b W).pull e) hm
  exact ⟨read_direct (m:=m) (count:=fun y => (π y).a) hd,
    read_full (m:=m) a' hd,read_band (m:=m) (count:=fun y => (π y).a) hb,
    projection ((depth b W next).pull e) (tail_value e atPos next)⟩

theorem column (e : Embeds E (ctx b W) π)
    {g : (y : Y) → Direct p (directRows p m (π y).a)}
    {f : (y : Y) → Full p (25*m) (π y).a}
    (hg : Series E g) (hf : Series E f) :
    NatFast E (fun y => (Numbering.labels p (π y).h
      ((highMap p m (π y).a).symm (g y,f y))).val) :=
  (restore_high (m:=m) ((width b W).pull e) hg hf).label ((high_width b W).pull e)

end Task
end Word3.Probe.Link.Launch
