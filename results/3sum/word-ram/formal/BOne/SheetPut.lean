import BOne.SheetBands

/-! Copy the real answer vector from the shared temporary band
to the cell reserved for its layer triple, preserving every other
reserved output independently of its current contents. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 8900
set_option synthInstance.maxSize 16384
namespace BOne.Window.Board
open Word3 Word3.Ram BOne.Arrays
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}
local notation "V" => Board T w U cut
local notation "G" => Grid T w U cut

theorem save (i : Triple p) (large : minimum p ≤ cut)
    (cmd : Paid G freeSize bill (M:=queries) (fun b => Emitter.raw (data i b))) :
    Does G bill (Saved i) := by
  have src := back (T:=T) (w:=w) (U:=U) (cut:=cut) 3
  have p := src.nat low_fast
  have f := pool_free (T:=T) (w:=w) (U:=U) large
  have step := cmd.code.at_base p f
  let g := fun b : V => Emitter.raw (data i b)
  let H := holding G low (N:=queries) g
  have r := Arrays.forget G low (N:=queries) g
  have l : Fill.Free H (port i) queries :=
    keep_free (N:=queries) g (sheet_free i large) fun b => .inl (b.port_le i)
  have ret := Fill.start (f:=g) l (r.nat (src.nat (port_fast i))) (r.nat (src.nat queries_fast))
    (from_hold cmd.word p)
  have fee (b : V) : b.queries ≤ bill b :=
    b.cost_rows.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt b.r.x.positive)
      (by decide : Seven.memBits ≤ Physical.Task.steps))
  refine repeat_two step (ret.widen fee) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro b D m y _ s
    obtain ⟨a,k⟩ := f.place s.1
    exact ⟨s.1,a,(Nat.add_le_add_left (cmd.large b) _).trans k,s.2.2⟩
  · intro b D m y z _ s t
    refine ⟨t.1.1,t.2.2,?_⟩
    intro j low hi away
    exact (t.2.1 j (.inr low) away).trans (s.2.1 j (.inr low) (.inl hi))

end BOne.Window.Board
