import Word3.LinkPageData

/-! Decode the fields stored by the selected plan itself. No extra
trial projection is added here. -/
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
namespace Page
variable {x : Page p m W U} {D : Device} {mem : Store}
  {Y : Type} {E : Context Y} {π : Y → Page p m W U} {a f : Y → ℕ}

section
variable {pos : (y : Y) → Fin (π y).task.J.total} (e : Embeds E (ctx b W U) π)
    (atPos : NatFast E (fun y => (pos y).val))
include e atPos

theorem high_pack :
    NatFast E (fun y => Rank.Packed.pack
      ((π y).task.old.high ((π y).task.J.all (pos y)))) := by
  apply fetch e ((e.nat (prefixAt b W U)).add atPos)
  · intro y
    have := (π y).task.areas
    have := (pos y).isLt
    left
    unfold J Job.static;omega
  · intro y u g
    have h := g.labels.high (pos y)
    unfold Job.HCode plan at h
    rw [Task.current_high] at h
    exact h
  · exact (((high_width b W U).pull e).capacity p).word.of_le fun _ => (Rank.Packed.pack_lt _).le

theorem band_pack :
    NatFast E (fun y => Rank.Packed.pack
      ((π y).task.old.low ((π y).task.J.all (pos y)))) := by
  apply fetch e ((e.nat (bandAt b W U)).add atPos)
  · intro y
    have := (π y).task.areas
    have := (pos y).isLt
    left
    unfold J Job.static;omega
  · intro y u g
    have h := g.labels.middle (pos y)
    unfold Job.DCode plan v at h
    rw [Task.current_band] at h
    exact h
  · exact (((mid_width b W U).pull e).capacity p).word.of_le fun _ => (Rank.Packed.pack_lt _).le

theorem tail_pack :
    NatFast E (fun y => Rank.Packed.pack
      ((π y).task.result b (π y).trial ((π y).task.J.all (pos y)))) := by
  apply fetch e ((e.nat (tailAt b W U)).add atPos)
  · intro y
    have := (π y).task.areas
    have := (pos y).isLt
    left
    unfold J Job.static;omega
  · intro y u g
    have h := g.labels.tail (pos y)
    unfold Job.TCode plan v at h
    rw [Task.current_tail] at h
    exact h
  · exact (((tail b W U).pull e).capacity p).word.of_le fun _ => (Rank.Packed.pack_lt _).le

theorem labels :
    FieldReads E (p:=p) (k:=25*m) (a:=fun y => (π y).task.a)
      (d:=fun y => directRows p m (π y).task.a) (v:=fun y => (π y).v)
      (fun y => Task.fields b (π y).task (π y).trial ((π y).task.J.all (pos y))) := by
  have hw := (width b W U).pull e
  have hd := projection ((high_width b W U).pull e) (high_pack e atPos)
  have hm := projection ((mid_width b W U).pull e) (band_pack e atPos)
  exact ⟨read_direct (m:=m) (count:=fun y => (π y).task.a) hd,
    read_full (m:=m) hw hd,read_band (m:=m) (count:=fun y => (π y).task.a) hm,
    projection ((tail b W U).pull e) (tail_pack e atPos)⟩

end
end Page
end Word3.Probe.Link.Launch
