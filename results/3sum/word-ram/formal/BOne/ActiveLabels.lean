import BOne.PrimaryRead

/-! Recover all charged high, site and tail digits of each primary
occurrence. The packed low block stores the newest row first. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Deploy
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (e : Embeds E (Board.ctx T w U cut) π)

namespace Board
include e in
theorem vector {d u : X → ℕ} {v : (x : X) → Rank.Dig p (d x)}
    (hd : Width E d) (hu : NatFast E u)
    (lo : ∀ x, 22 ≤ u x ∧ u x < (π x).r.start)
    (read : ∀ x y, (π x).r.Stored y → y (u x) = (Rank.Packed.pack (v x):ℤ)) :
    Series E v := by
  apply Probe.Link.projection hd
  apply Board.read e hu lo read
  simp only [Int.natAbs_natCast]
  exact (hd.short.pow p).of_le fun _ => (Rank.Packed.pack_lt _).le
end Board

namespace Page
variable (r : Page T w U)
theorem cell_room (j : Fin r.j.total) (l : ℕ) (hl : l ≤ 2) :
    22 ≤ r.j.O+l*r.j.total+j.val ∧ r.j.O+l*r.j.total+j.val < r.start := by
  have h := r.earlier
  have v := Nat.mul_le_mul_right r.j.total hl
  have lo := r.j.hlow
  omega
end Page

namespace Side
variable (s : Side) (r : Page T w U) (i : Fin (s.count r))

def hi := r.P.high (s.vector r.D (s.row r i))
def mid := Rank.middleMap r.b r.c r.P (s.vector r.D (s.row r i))
def hue := Rank.tailMap r.b r.c r.P (s.vector r.D (s.row r i))

theorem packed {y : Store} (hy : r.Stored y) :
    let a := s.position r i
    y (r.j.O+a.val) = (Rank.Packed.pack (s.hi r i):ℤ) ∧
    y (r.j.O+r.j.total+a.val) = (Rank.Packed.pack (s.mid r i):ℤ) ∧
    y (r.j.O+2*r.j.total+a.val) = (Rank.Packed.pack (s.hue r i):ℤ) := by
  intro a
  have h := s.vector_at r i
  exact ⟨(hy.labels.high a).trans (congrArg (fun v => (Rank.Packed.pack (r.P.high v):ℤ)) h),
    (hy.labels.middle a).trans (congrArg (fun v =>
      (Rank.Packed.pack (Rank.middleMap r.b r.c r.P v):ℤ)) h),
    (hy.labels.tail a).trans (congrArg (fun v =>
      (Rank.Packed.pack (Rank.tailMap r.b r.c r.P v):ℤ)) h)⟩

open Board
include e in
theorem digits {t : (x : X) → Fin (s.count (π x).r)} (ht : NatFast E (fun x => (t x).val)) :
    Series E (fun x => s.hi (π x).r (t x)) ∧
    Series E (fun x => s.mid (π x).r (t x)) ∧
    Series E (fun x => s.hue (π x).r (t x)) := by
  have a := s.ordinal e ht
  have b := e.nat labelsAt
  have c := e.nat total
  obtain ⟨h,l,u⟩ := sizes (T:=T) (w:=w) (U:=U) (cut:=cut)
  refine ⟨?_,?_,?_⟩
  · apply Board.vector e (h.pull e) (b.add a)
    · intro x
      simpa only [zero_mul,add_zero] using
        (π x).r.cell_room (s.position (π x).r (t x)) 0 (by decide)
    · exact fun x _ hy => (s.packed (π x).r (t x) hy).1
  · apply Board.vector e (l.pull e) ((b.add c).add a)
    · intro x
      simpa only [one_mul] using (π x).r.cell_room (s.position (π x).r (t x)) 1 (by decide)
    · exact fun x _ hy => (s.packed (π x).r (t x) hy).2.1
  · apply Board.vector e (u.pull e) ((b.add ((NatFast.const _ 2).mul c)).add a)
    · exact fun x => (π x).r.cell_room _ 2 le_rfl
    · exact fun x _ hy => (s.packed (π x).r (t x) hy).2.2

end Side
end BOne.Window
