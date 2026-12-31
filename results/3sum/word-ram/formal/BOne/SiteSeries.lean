import BOne.ColorSeries
import BOne.BuildBanks

/-! The active site at an arbitrary padded index, and the equality
test needed for ignoring the complement of the padded domain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 12500
open scoped Classical
namespace BOne.Window
open Word3 Word3.Ram
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (e : Embeds E (Board.ctx T w U cut) π)
  {z : (x : X) → (π x).r.Place} (a : Series E (N:=fun x => (π x).r.depth) (fun x => (z x).1))
  (b : Series E (N:=fun x => (π x).r.depth) (fun x => (z x).2))

include e
theorem address_words (v : (x : X) → (π x).r.Key)
    (h : Series E (N:=fun x => (π x).r.a) (fun x => (v x).1))
    (f : Series E (N:=fun x => (π x).r.b) (fun x => (v x).2)) :
    NatFast E (fun x => (π x).r.slot (v x)) := by
  obtain ⟨a,b,_⟩ := Board.sizes (T:=T) (w:=w) (U:=U) (cut:=cut)
  exact ((Probe.Link.projection_word (a.pull e) h).mul ((b.pull e).capacity p)).add
    (Probe.Link.projection_word (b.pull e) f)

theorem full_words (v : (x : X) → (π x).r.Key)
    (h : Series E (N:=fun x => (π x).r.a) (fun x => (v x).1))
    (f : Series E (N:=fun x => (π x).r.b) (fun x => (v x).2)) :
    Series E (N:=fun x => (π x).r.depth) (fun x => ((π x).r.full (v x)).1) ∧
      Series E (N:=fun x => (π x).r.depth) (fun x => ((π x).r.full (v x)).2) := by
  obtain ⟨ha,hb,_⟩ := Board.sizes (T:=T) (w:=w) (U:=U) (cut:=cut)
  have hs := (Board.repeatCount (T:=T) (w:=w) (U:=U) (cut:=cut)).pull e
  exact ⟨split_series (d:=Seven.highBits*m) hs.read
      (zero_extend (fun x => (π x).r.high) (e.nat ha.read) h),
    split_series (d:=Seven.siteBits*m) hs.read
      (zero_extend (fun x => (π x).r.middle) (e.nat hb.read) f)⟩

include a b
theorem location :
    let v := fun x => (π x).r.decode (z x)
    NatFast E (fun x => (π x).r.slot (v x)) ∧
      Tests E (fun x => (π x).r.full (v x) = z x) := by
  intro v
  have hs := (Board.repeatCount (T:=T) (w:=w) (U:=U) (cut:=cut)).pull e
  have h : Series E (N:=fun x => (π x).r.a) (fun x => (v x).1) :=
    take_series (fun x => (π x).r.high) (join_series hs.read a)
  have f : Series E (N:=fun x => (π x).r.b) (fun x => (v x).2) :=
    take_series (fun x => (π x).r.middle) (join_series hs.read b)
  obtain ⟨aa,bb⟩ := full_words e v h f
  refine ⟨address_words e v h f,?_⟩
  exact ((Series.equal hs aa a).and (Series.equal hs bb b)).change
    fun _ => Prod.ext_iff.symm

end BOne.Window
